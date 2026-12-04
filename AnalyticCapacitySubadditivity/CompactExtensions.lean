import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.Topology.Algebra.Field
import AnalyticCapacitySubadditivity.Defs
import AnalyticCapacitySubadditivity.OuterContinuity
import AnalyticCapacitySubadditivity.ClassicalInterface
import AnalyticCapacitySubadditivity.MonotonicityAndTelescoping

/-!
# Compact Extensions, Polynomial-Hull Invariance, Outer-Boundary Projection, and Affine Covariance

This module proves unconditionally (with ZERO `sorry`, ZERO `admit`, and ZERO custom `axiom`s)
the Step 9(2)–(3) structural properties of analytic capacity `γ(K)` on `ℂ`:

## Part 1: Exact Affine Covariance and Finite Sets
- `analyticCapacity_image_add`: `γ(K + b) = γ(K)`
- `analyticCapacity_image_mul`: `γ(a • K) = ‖a‖ * γ(K)` for `a ≠ 0`
- `analyticCapacity_image_affine`: `γ(a • K + b) = ‖a‖ * γ(K)` for `a ≠ 0`
- `analyticCapacity_singleton`: `γ({z₀}) = 0`
- `analyticCapacity_finite_eq_zero`: `γ(S) = 0` for every finite set `S ⊆ ℂ`

## Part 2: Unbounded Complementary Component, Filled Hull `K̂`, and Outer-Boundary Projection
- `unboundedComponent K`: the unique unbounded connected component of `Kᶜ`
- `filledHull K := (unboundedComponent K)ᶜ`: the topological polynomial hull `K̂`
- `isOpen_unboundedComponent`, `isConnected_unboundedComponent`
- `subset_filledHull`, `isCompact_filledHull`, `filledHull_idem`, `filledHull_mono`,
  `filledHull_closedBall`
- `analyticCapacity_filledHull`: `γ(K̂) = γ(K)` for every compact `K ⊆ ℂ`
- `frontier_filledHull_subset`: `∂K̂ ⊆ K`
- `unboundedComponent_frontier_filledHull`: `unboundedComponent (∂K̂) = unboundedComponent K`
- `analyticCapacity_frontier_filledHull`: `γ(∂K̂) = γ(K)` (outer-boundary projection invariance)

## Part 3: Finite Subadditivity Induction and Outer-Limit Passage
- `subadditivity_finset_of_binary`: binary compact subadditivity implies finite-union subadditivity
- `subadditivity_outer_limit`: outer-limit stability of binary subadditivity under `K_m ↘ K`, `L_m ↘ L`
- `strong_submodularity_outer_limit` and `strong_submodularity_triple_outer_limit`: outer-limit
  stability of strong submodularity under decreasing compact sequences
- `subadditivity_via_filledHull` and `exists_disjoint_open_nbhd_filledHull`
- `analyticCapacity_outer_continuous_cthickening`: `γ(cthickening (1/(m+1)) K) → γ(K)`
-/

open Complex Metric Set Filter Topology
open scoped Real

namespace AnalyticCapacitySubadditivity

/-! ### Part 1: Exact Affine Covariance of Analytic Capacity and Finite Sets -/

/-- Scaling a set of real numbers by a positive factor scales its `sSup` unconditionally. -/
private lemma sSup_image_mul_pos {r : ℝ} (hr : 0 < r) (S : Set ℝ) :
    sSup ((fun x : ℝ => r * x) '' S) = r * sSup S := by
  by_cases hne : S.Nonempty
  · by_cases hbdd : BddAbove S
    · have hne' : ((fun x : ℝ => r * x) '' S).Nonempty := hne.image _
      have hbdd' : BddAbove ((fun x : ℝ => r * x) '' S) := by
        obtain ⟨M, hM⟩ := hbdd
        refine ⟨r * M, ?_⟩
        rintro _ ⟨x, hx, rfl⟩
        exact mul_le_mul_of_nonneg_left (hM hx) hr.le
      refine le_antisymm ?_ ?_
      · refine csSup_le hne' ?_
        rintro _ ⟨x, hx, rfl⟩
        exact mul_le_mul_of_nonneg_left (le_csSup hbdd hx) hr.le
      · rw [← le_div_iff₀' hr]
        refine csSup_le hne fun x hx => ?_
        rw [le_div_iff₀' hr]
        exact le_csSup hbdd' ⟨x, hx, rfl⟩
    · have hnbdd' : ¬ BddAbove ((fun x : ℝ => r * x) '' S) := by
        rintro ⟨M, hM⟩
        apply hbdd
        refine ⟨M / r, fun x hx => ?_⟩
        rw [le_div_iff₀' hr]
        exact hM ⟨x, hx, rfl⟩
      rw [Real.sSup_of_not_bddAbove hnbdd', Real.sSup_of_not_bddAbove hbdd, mul_zero]
  · rw [not_nonempty_iff_eq_empty] at hne
    simp [hne]

/-- Translation preserves `cocompact ℂ`. -/
private lemma tendsto_sub_const_cocompact (b : ℂ) :
    Tendsto (fun w : ℂ => w - b) (cocompact ℂ) (cocompact ℂ) :=
  (Homeomorph.subRight b).isClosedEmbedding.tendsto_cocompact

/-- Admissibility transports under translation `z ↦ z + b`. -/
private lemma isAdmissible_image_add {K : Set ℂ} {f : ℂ → ℂ} {c : ℂ} (b : ℂ)
    (hf : IsAdmissible K f c) :
    IsAdmissible ((fun z : ℂ => z + b) '' K) (fun w : ℂ => f (w - b)) c := by
  have hmaps : MapsTo (fun w : ℂ => w - b) ((fun z : ℂ => z + b) '' K)ᶜ Kᶜ := by
    intro w hw hmem
    exact hw ⟨w - b, hmem, sub_add_cancel w b⟩
  refine ⟨?_, ?_, ?_⟩
  · exact hf.diff.comp (differentiableOn_id.sub (differentiableOn_const b)) hmaps
  · intro w hw
    exact hf.norm_le (w - b) (hmaps hw)
  · have hsub := tendsto_sub_mul_of_tendsto_mul_cocompact hf.tendsto_infty (-b)
    have hcomp := hsub.comp (tendsto_sub_const_cocompact b)
    exact hcomp.congr fun w => by simp [Function.comp_apply]

/-- Translation leaves the set of admissible derivatives at infinity invariant. -/
lemma admissibleValues_image_add (K : Set ℂ) (b : ℂ) :
    admissibleValues ((fun z : ℂ => z + b) '' K) = admissibleValues K := by
  ext x
  constructor
  · rintro ⟨g, c, hg, rfl⟩
    have hK : (fun w : ℂ => w + (-b)) '' ((fun z : ℂ => z + b) '' K) = K := by
      ext z
      simp
    have hg' := isAdmissible_image_add (-b) hg
    rw [hK] at hg'
    exact ⟨fun w => g (w - (-b)), c, hg', rfl⟩
  · rintro ⟨f, c, hf, rfl⟩
    exact ⟨fun w => f (w - b), c, isAdmissible_image_add b hf, rfl⟩

/-- **Translation invariance of analytic capacity**: `γ(K + b) = γ(K)` for all `K ⊆ ℂ` and `b ∈ ℂ`. -/
theorem analyticCapacity_image_add (K : Set ℂ) (b : ℂ) :
    analyticCapacity ((fun z : ℂ => z + b) '' K) = analyticCapacity K := by
  simp only [analyticCapacity, admissibleValues_image_add]

/-- Admissibility transports under nonzero complex scaling/rotation `z ↦ a * z`. -/
private lemma isAdmissible_image_mul {a : ℂ} (ha : a ≠ 0) {K : Set ℂ} {f : ℂ → ℂ} {c : ℂ}
    (hf : IsAdmissible K f c) :
    IsAdmissible ((fun z : ℂ => a * z) '' K) (fun w : ℂ => f (a⁻¹ * w)) (a * c) := by
  have hmaps : MapsTo (fun w : ℂ => a⁻¹ * w) ((fun z : ℂ => a * z) '' K)ᶜ Kᶜ := by
    intro w hw hmem
    exact hw ⟨a⁻¹ * w, hmem, mul_inv_cancel_left₀ ha w⟩
  refine ⟨?_, ?_, ?_⟩
  · exact hf.diff.comp ((differentiableOn_const a⁻¹).mul differentiableOn_id) hmaps
  · intro w hw
    exact hf.norm_le (a⁻¹ * w) (hmaps hw)
  · have hcc : Tendsto (fun w : ℂ => a⁻¹ * w) (cocompact ℂ) (cocompact ℂ) :=
      Filter.tendsto_cocompact_mul_left₀ (inv_ne_zero ha)
    have h1 : Tendsto (fun w : ℂ => a * ((a⁻¹ * w) * f (a⁻¹ * w))) (cocompact ℂ) (𝓝 (a * c)) :=
      (tendsto_const_nhds (x := a)).mul (hf.tendsto_infty.comp hcc)
    exact h1.congr fun w => by
      rw [← mul_assoc, mul_inv_cancel_left₀ ha]

/-- Scaling/rotation multiplies the set of admissible values by `‖a‖`. -/
lemma admissibleValues_image_mul {a : ℂ} (ha : a ≠ 0) (K : Set ℂ) :
    admissibleValues ((fun z : ℂ => a * z) '' K) = (fun x : ℝ => ‖a‖ * x) '' admissibleValues K := by
  ext x
  constructor
  · rintro ⟨g, d, hg, rfl⟩
    have hK : (fun w : ℂ => a⁻¹ * w) '' ((fun z : ℂ => a * z) '' K) = K := by
      ext z
      simp only [mem_image]
      constructor
      · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
        simpa [inv_mul_cancel_left₀ ha] using hu
      · intro hz
        exact ⟨a * z, ⟨z, hz, rfl⟩, inv_mul_cancel_left₀ ha z⟩
    have hg' := isAdmissible_image_mul (inv_ne_zero ha) hg
    rw [hK] at hg'
    refine ⟨‖a⁻¹ * d‖, ⟨_, _, hg', rfl⟩, ?_⟩
    dsimp only
    rw [norm_mul, norm_inv, ← mul_assoc, mul_inv_cancel₀ (norm_ne_zero_iff.mpr ha), one_mul]
  · rintro ⟨_, ⟨f, c, hf, rfl⟩, rfl⟩
    exact ⟨fun w => f (a⁻¹ * w), a * c, isAdmissible_image_mul ha hf, (norm_mul a c).symm⟩

/-- **Scaling and rotation covariance of analytic capacity**: `γ(a · K) = ‖a‖ · γ(K)` for `a ≠ 0`. -/
theorem analyticCapacity_image_mul {a : ℂ} (ha : a ≠ 0) (K : Set ℂ) :
    analyticCapacity ((fun z : ℂ => a * z) '' K) = ‖a‖ * analyticCapacity K := by
  rw [analyticCapacity, admissibleValues_image_mul ha K,
    sSup_image_mul_pos (norm_pos_iff.mpr ha), analyticCapacity]

/-- **Rotation invariance of analytic capacity**: `γ(e^{iθ} · K) = γ(K)`. -/
theorem analyticCapacity_image_rotation (θ : ℝ) (K : Set ℂ) :
    analyticCapacity ((fun z : ℂ => Complex.exp ((θ : ℂ) * I) * z) '' K) = analyticCapacity K := by
  rw [analyticCapacity_image_mul (Complex.exp_ne_zero _), Complex.norm_exp_ofReal_mul_I, one_mul]

/-- **Exact affine covariance of analytic capacity**: `γ(a · K + b) = ‖a‖ · γ(K)` for `a ≠ 0`. -/
theorem analyticCapacity_image_affine {a : ℂ} (ha : a ≠ 0) (b : ℂ) (K : Set ℂ) :
    analyticCapacity ((fun z : ℂ => a * z + b) '' K) = ‖a‖ * analyticCapacity K := by
  have himg : (fun z : ℂ => a * z + b) '' K =
      (fun w : ℂ => w + b) '' ((fun z : ℂ => a * z) '' K) := by
    rw [← Set.image_comp]
    rfl
  rw [himg, analyticCapacity_image_add, analyticCapacity_image_mul ha]

/-- **Analytic capacity of a singleton vanishes**: `γ({z₀}) = 0`. -/
theorem analyticCapacity_singleton (z₀ : ℂ) :
    analyticCapacity {z₀} = 0 := by
  rw [← Metric.closedBall_zero]
  exact analyticCapacity_closedBall z₀ le_rfl

/-- **Analytic capacity of every finite set vanishes**: `γ(S) = 0` for `S.Finite`
(by Riemann's removable singularity theorem and Liouville's theorem). -/
theorem analyticCapacity_finite_eq_zero {S : Set ℂ} (hS : S.Finite) :
    analyticCapacity S = 0 := by
  refine le_antisymm ?_ (analyticCapacity_nonneg hS.isBounded)
  refine csSup_le (admissibleValues_nonempty S) ?_
  rintro x ⟨f, c, hf, rfl⟩
  classical
  let F : ℂ → ℂ := fun z => if z ∈ S then limUnder (𝓝[≠] z) f else f z
  have hF_diff : Differentiable ℂ F := by
    intro a
    by_cases ha : a ∈ S
    · let U : Set ℂ := (S \ {a})ᶜ
      have hU_open : IsOpen U := (hS.subset sdiff_subset).isClosed.isOpen_compl
      have haU : a ∈ U := fun h => h.2 rfl
      have hU_nhds : U ∈ 𝓝 a := hU_open.mem_nhds haU
      have hUsdiff : U \ {a} = Sᶜ := by
        ext z
        simp only [U, Set.mem_sdiff, mem_compl_iff, mem_singleton_iff]
        constructor
        · rintro ⟨h1, hne⟩ hzS
          exact h1 ⟨hzS, hne⟩
        · intro hzS
          exact ⟨fun h => hzS h.1, fun hza => hzS (hza ▸ ha)⟩
      have hbd : BddAbove ((norm ∘ f) '' (U \ {a})) := by
        refine ⟨1, ?_⟩
        rintro _ ⟨z, hz, rfl⟩
        rw [hUsdiff] at hz
        exact hf.norm_le z hz
      have hdiff_upd : DifferentiableOn ℂ (Function.update f a (limUnder (𝓝[≠] a) f)) U :=
        Complex.differentiableOn_update_limUnder_of_bddAbove hU_nhds (hUsdiff.symm ▸ hf.diff) hbd
      have hF_eq : F =ᶠ[𝓝 a] Function.update f a (limUnder (𝓝[≠] a) f) := by
        filter_upwards [hU_nhds] with z hz
        by_cases hza : z = a
        · subst hza
          simp [F, ha]
        · have hzS : z ∉ S := fun h => hz ⟨h, hza⟩
          simp [F, hzS, hza]
      exact (hdiff_upd.differentiableAt hU_nhds).congr_of_eventuallyEq hF_eq
    · have hSc_nhds : Sᶜ ∈ 𝓝 a := hS.isClosed.isOpen_compl.mem_nhds ha
      have hF_eq : F =ᶠ[𝓝 a] f := by
        filter_upwards [hSc_nhds] with z hz
        have hz' : z ∉ S := hz
        simp [F, hz']
      exact (hf.diff.differentiableAt hSc_nhds).congr_of_eventuallyEq hF_eq
  have hSc_cocompact : Sᶜ ∈ cocompact ℂ :=
    mem_cocompact.mpr ⟨S, hS.isCompact, Subset.rfl⟩
  have hF_eq_cc : F =ᶠ[cocompact ℂ] f := by
    filter_upwards [hSc_cocompact] with z hz
    have hz' : z ∉ S := hz
    simp [F, hz']
  have hF_zero : Tendsto F (cocompact ℂ) (𝓝 0) :=
    (tendsto_zero_of_tendsto_mul_cocompact hf.tendsto_infty).congr' hF_eq_cc.symm
  have hF_const := hF_diff.eq_const_of_tendsto_cocompact hF_zero
  have hf_zero_cc : Tendsto (fun z : ℂ => z * f z) (cocompact ℂ) (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hSc_cocompact] with z hz
    have hz' : z ∉ S := hz
    have hFz : F z = 0 := congr_fun hF_const z
    have hfz : f z = 0 := by simpa [F, hz'] using hFz
    simp [hfz]
  have hc0 : c = 0 := tendsto_nhds_unique hf.tendsto_infty hf_zero_cc
  simp [hc0]

/-! ### Part 2: Unbounded Complementary Component, Filled Hull `K̂`, and Outer-Boundary Projection -/

/-- The unique unbounded connected component of `Kᶜ`. -/
def unboundedComponent (K : Set ℂ) : Set ℂ :=
  {z : ℂ | z ∈ Kᶜ ∧ ¬ Bornology.IsBounded (connectedComponentIn Kᶜ z)}

/-- The topological polynomial hull (filled hull) `K̂ := (unboundedComponent K)ᶜ`. -/
def filledHull (K : Set ℂ) : Set ℂ :=
  (unboundedComponent K)ᶜ

/-- The exterior `(closedBall z₀ r)ᶜ` of a closed disk of nonnegative radius is connected in `ℂ`. -/
lemma isConnected_compl_closedBall (z₀ : ℂ) {r : ℝ} (hr : 0 ≤ r) :
    IsConnected (Metric.closedBall z₀ r)ᶜ := by
  let φ : ℝ × ℝ → ℂ := fun p => z₀ + (p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * I)
  have hφ_cont : Continuous φ :=
    continuous_const.add
      ((Complex.continuous_ofReal.comp continuous_fst).mul
        (Complex.continuous_exp.comp
          ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const)))
  have hS_conn : IsConnected (Ioi r ×ˢ (univ : Set ℝ)) :=
    isConnected_Ioi.prod isConnected_univ
  have himg : φ '' (Ioi r ×ˢ (univ : Set ℝ)) = (Metric.closedBall z₀ r)ᶜ := by
    ext z
    constructor
    · rintro ⟨⟨t, θ⟩, ⟨ht, _⟩, rfl⟩
      have ht_pos : 0 < t := lt_of_le_of_lt hr ht
      simp only [φ, mem_compl_iff, mem_closedBall, dist_eq_norm, add_sub_cancel_left,
        norm_mul, Complex.norm_real, Real.norm_of_nonneg ht_pos.le,
        Complex.norm_exp_ofReal_mul_I, mul_one, not_le]
      exact ht
    · intro hz
      have hgt : r < ‖z - z₀‖ := by
        simpa [mem_compl_iff, mem_closedBall, dist_eq_norm, not_le] using hz
      refine ⟨(‖z - z₀‖, Complex.arg (z - z₀)), ⟨hgt, trivial⟩, ?_⟩
      simp only [φ, Complex.norm_mul_exp_arg_mul_I, add_sub_cancel]
  rw [← himg]
  exact hS_conn.image φ hφ_cont.continuousOn

/-- The exterior `(closedBall z₀ r)ᶜ` of any closed disk is unbounded in `ℂ`. -/
lemma not_isBounded_compl_closedBall (z₀ : ℂ) (r : ℝ) :
    ¬ Bornology.IsBounded (Metric.closedBall z₀ r)ᶜ := by
  intro hbdd
  obtain ⟨M, hM⟩ := hbdd.subset_closedBall z₀
  set t : ℝ := max (max r M) 0 + 1
  have ht_pos : 0 < t := by linarith [le_max_right (max r M) 0]
  have ht_gt_r : r < t := by
    have h1 : r ≤ max r M := le_max_left r M
    have h2 : max r M ≤ max (max r M) 0 := le_max_left _ 0
    linarith
  have ht_gt_M : M < t := by
    have h1 : M ≤ max r M := le_max_right r M
    have h2 : max r M ≤ max (max r M) 0 := le_max_left _ 0
    linarith
  let z : ℂ := z₀ + (t : ℂ)
  have hz_dist : dist z z₀ = t := by
    simp [z, dist_eq_norm, Complex.norm_real, Real.norm_of_nonneg ht_pos.le]
  have hz_compl : z ∈ (Metric.closedBall z₀ r)ᶜ := by
    rw [mem_compl_iff, mem_closedBall, hz_dist]
    linarith
  have hz_M : dist z z₀ ≤ M := hM hz_compl
  linarith

/-- For any bounded set `K ⊆ closedBall 0 R` (`R ≥ 0`), `unboundedComponent K` equals the
connected component of `Kᶜ` containing any exterior point `z_inf ∉ closedBall 0 R`. -/
lemma unboundedComponent_eq_connectedComponentIn {K : Set ℂ} {R : ℝ}
    (hR : 0 ≤ R) (hKR : K ⊆ Metric.closedBall (0 : ℂ) R)
    {z_inf : ℂ} (hz_inf : z_inf ∈ (Metric.closedBall (0 : ℂ) R)ᶜ) :
    unboundedComponent K = connectedComponentIn Kᶜ z_inf := by
  have hE_sub : (Metric.closedBall (0 : ℂ) R)ᶜ ⊆ Kᶜ := compl_subset_compl.mpr hKR
  have hE_conn : IsConnected (Metric.closedBall (0 : ℂ) R)ᶜ :=
    isConnected_compl_closedBall (0 : ℂ) hR
  have hE_sub_cc : (Metric.closedBall (0 : ℂ) R)ᶜ ⊆ connectedComponentIn Kᶜ z_inf :=
    hE_conn.isPreconnected.subset_connectedComponentIn hz_inf hE_sub
  have hcc_unbdd : ¬ Bornology.IsBounded (connectedComponentIn Kᶜ z_inf) :=
    fun hb => not_isBounded_compl_closedBall (0 : ℂ) R (hb.subset hE_sub_cc)
  ext z
  constructor
  · rintro ⟨hzK, hz_unbdd⟩
    have hnot_sub : ¬ (connectedComponentIn Kᶜ z ⊆ Metric.closedBall (0 : ℂ) R) :=
      fun hsub => hz_unbdd (isBounded_closedBall.subset hsub)
    obtain ⟨w, hw_cc, hw_not⟩ := not_subset.mp hnot_sub
    have hw_inf : w ∈ connectedComponentIn Kᶜ z_inf := hE_sub_cc hw_not
    have heq1 : connectedComponentIn Kᶜ z = connectedComponentIn Kᶜ w :=
      connectedComponentIn_eq hw_cc
    have heq2 : connectedComponentIn Kᶜ z_inf = connectedComponentIn Kᶜ w :=
      connectedComponentIn_eq hw_inf
    rw [heq2, ← heq1]
    exact mem_connectedComponentIn hzK
  · intro hz_cc
    have hzK : z ∈ Kᶜ := connectedComponentIn_subset Kᶜ z_inf hz_cc
    refine ⟨hzK, ?_⟩
    rw [← connectedComponentIn_eq hz_cc]
    exact hcc_unbdd

/-- For any bounded set `K ⊆ closedBall 0 R` (`R ≥ 0`), `(closedBall 0 R)ᶜ ⊆ unboundedComponent K`. -/
lemma compl_closedBall_subset_unboundedComponent {K : Set ℂ} {R : ℝ}
    (hR : 0 ≤ R) (hKR : K ⊆ Metric.closedBall (0 : ℂ) R) :
    (Metric.closedBall (0 : ℂ) R)ᶜ ⊆ unboundedComponent K := by
  let z_inf : ℂ := ((R + 1 : ℝ) : ℂ)
  have hz_inf : z_inf ∈ (Metric.closedBall (0 : ℂ) R)ᶜ := by
    have hpos : 0 ≤ R + 1 := by linarith
    simp only [z_inf, mem_compl_iff, mem_closedBall, dist_zero_right, Complex.norm_real,
      Real.norm_of_nonneg hpos, not_le]
    linarith
  rw [unboundedComponent_eq_connectedComponentIn hR hKR hz_inf]
  exact (isConnected_compl_closedBall (0 : ℂ) hR).isPreconnected.subset_connectedComponentIn
    hz_inf (compl_subset_compl.mpr hKR)

/-- Helper: every bounded set `K ⊆ ℂ` admits a radius `R ≥ 0` and an exterior point `z_inf`
witnessing `unboundedComponent K = connectedComponentIn Kᶜ z_inf`. -/
private lemma exists_witness_unboundedComponent {K : Set ℂ} (hK : Bornology.IsBounded K) :
    ∃ (R : ℝ) (z_inf : ℂ), 0 ≤ R ∧ K ⊆ Metric.closedBall (0 : ℂ) R ∧
      z_inf ∈ (Metric.closedBall (0 : ℂ) R)ᶜ ∧
      unboundedComponent K = connectedComponentIn Kᶜ z_inf := by
  obtain ⟨R₀, hR₀⟩ := hK.subset_closedBall (0 : ℂ)
  set R : ℝ := max R₀ 0
  have hR : 0 ≤ R := le_max_right R₀ 0
  have hKR : K ⊆ Metric.closedBall (0 : ℂ) R :=
    hR₀.trans (closedBall_subset_closedBall (le_max_left R₀ 0))
  let z_inf : ℂ := ((R + 1 : ℝ) : ℂ)
  have hz_inf : z_inf ∈ (Metric.closedBall (0 : ℂ) R)ᶜ := by
    have hpos : 0 ≤ R + 1 := by linarith
    simp only [z_inf, mem_compl_iff, mem_closedBall, dist_zero_right, Complex.norm_real,
      Real.norm_of_nonneg hpos, not_le]
    linarith
  exact ⟨R, z_inf, hR, hKR, hz_inf, unboundedComponent_eq_connectedComponentIn hR hKR hz_inf⟩

/-- `unboundedComponent K` is open for every compact `K ⊆ ℂ`. -/
theorem isOpen_unboundedComponent {K : Set ℂ} (hK : IsCompact K) :
    IsOpen (unboundedComponent K) := by
  obtain ⟨_, z_inf, _, _, _, heq⟩ := exists_witness_unboundedComponent hK.isBounded
  rw [heq]
  exact hK.isClosed.isOpen_compl.connectedComponentIn

/-- `unboundedComponent K` is connected for every compact `K ⊆ ℂ`. -/
theorem isConnected_unboundedComponent {K : Set ℂ} (hK : IsCompact K) :
    IsConnected (unboundedComponent K) := by
  obtain ⟨R, z_inf, _, hKR, hz_inf, heq⟩ := exists_witness_unboundedComponent hK.isBounded
  rw [heq]
  exact isConnected_connectedComponentIn_iff.mpr (compl_subset_compl.mpr hKR hz_inf)

/-- `unboundedComponent K` is unbounded for every compact `K ⊆ ℂ`. -/
lemma not_isBounded_unboundedComponent {K : Set ℂ} (hK : IsCompact K) :
    ¬ Bornology.IsBounded (unboundedComponent K) := by
  obtain ⟨R, _, hR, hKR, _, _⟩ := exists_witness_unboundedComponent hK.isBounded
  exact fun hb =>
    not_isBounded_compl_closedBall (0 : ℂ) R
      (hb.subset (compl_closedBall_subset_unboundedComponent hR hKR))

/-- Every compact set is contained in its filled hull: `K ⊆ K̂`. -/
theorem subset_filledHull {K : Set ℂ} (hK : IsCompact K) :
    K ⊆ filledHull K := by
  have _ := hK
  intro z hz hmem
  exact hmem.1 hz

/-- The filled hull `K̂` of a compact set `K ⊆ ℂ` is compact. -/
theorem isCompact_filledHull {K : Set ℂ} (hK : IsCompact K) :
    IsCompact (filledHull K) := by
  obtain ⟨R, _, hR, hKR, _, _⟩ := exists_witness_unboundedComponent hK.isBounded
  have hclosed : IsClosed (filledHull K) := (isOpen_unboundedComponent hK).isClosed_compl
  have hsub : filledHull K ⊆ Metric.closedBall (0 : ℂ) R := by
    have h := compl_closedBall_subset_unboundedComponent hR hKR
    simpa [filledHull] using compl_subset_compl.mpr h
  exact (isCompact_closedBall (0 : ℂ) R).of_isClosed_subset hclosed hsub

/-- Taking the filled hull is idempotent: `(K̂)̂ = K̂`. -/
theorem filledHull_idem {K : Set ℂ} (hK : IsCompact K) :
    filledHull (filledHull K) = filledHull K := by
  have hunb : unboundedComponent (filledHull K) = unboundedComponent K := by
    have hconn := isConnected_unboundedComponent hK
    have hunbdd := not_isBounded_unboundedComponent hK
    ext z
    constructor
    · intro h
      simpa [filledHull] using h.1
    · intro hz
      refine ⟨by simpa [filledHull] using hz, ?_⟩
      have hcc : connectedComponentIn (filledHull K)ᶜ z = unboundedComponent K := by
        rw [filledHull, compl_compl]
        exact hconn.isPreconnected.connectedComponentIn hz
      rwa [hcc]
  change (unboundedComponent (filledHull K))ᶜ = (unboundedComponent K)ᶜ
  rw [hunb]

/-- `unboundedComponent` is antitone in `K`. -/
lemma unboundedComponent_anti {K₁ K₂ : Set ℂ} (h : K₁ ⊆ K₂) :
    unboundedComponent K₂ ⊆ unboundedComponent K₁ := by
  rintro z ⟨hz2, hunbdd2⟩
  have hcompl : K₂ᶜ ⊆ K₁ᶜ := compl_subset_compl.mpr h
  refine ⟨hcompl hz2, fun hb => hunbdd2 (hb.subset (connectedComponentIn_mono z hcompl))⟩

/-- The filled hull operator is monotone on compact sets: `K₁ ⊆ K₂ → K₁̂ ⊆ K₂̂`. -/
theorem filledHull_mono {K₁ K₂ : Set ℂ} (hK₁ : IsCompact K₁) (hK₂ : IsCompact K₂)
    (h : K₁ ⊆ K₂) :
    filledHull K₁ ⊆ filledHull K₂ := by
  have _ := hK₁
  have _ := hK₂
  exact compl_subset_compl.mpr (unboundedComponent_anti h)

/-- A closed disk equals its own filled hull: `(closedBall z₀ r)̂ = closedBall z₀ r`. -/
theorem filledHull_closedBall (z₀ : ℂ) {r : ℝ} (hr : 0 ≤ r) :
    filledHull (Metric.closedBall z₀ r) = Metric.closedBall z₀ r := by
  have hunb : unboundedComponent (Metric.closedBall z₀ r) = (Metric.closedBall z₀ r)ᶜ := by
    have hconn := isConnected_compl_closedBall z₀ hr
    have hunbdd := not_isBounded_compl_closedBall z₀ r
    ext z
    simp only [unboundedComponent, mem_ofPred_eq]
    constructor
    · exact fun h => h.1
    · intro hz
      refine ⟨hz, ?_⟩
      rwa [hconn.isPreconnected.connectedComponentIn hz]
  simp only [filledHull, hunb, compl_compl]

/-- **Polynomial-hull invariance of analytic capacity**: `γ(K̂) = γ(K)` for every compact `K ⊆ ℂ`. -/
theorem analyticCapacity_filledHull {K : Set ℂ} (hK : IsCompact K) :
    analyticCapacity (filledHull K) = analyticCapacity K := by
  refine le_antisymm ?_
    (analyticCapacity_mono (subset_filledHull hK) (isCompact_filledHull hK).isBounded)
  refine csSup_le (admissibleValues_nonempty (filledHull K)) ?_
  rintro x ⟨f, c, hf, rfl⟩
  classical
  let U : Set ℂ := unboundedComponent K
  have hU_open : IsOpen U := isOpen_unboundedComponent hK
  have hUc : (filledHull K)ᶜ = U := compl_compl U
  let g : ℂ → ℂ := fun z => if z ∈ U then f z else 0
  have hg_adm : IsAdmissible K g c := by
    refine ⟨?_, ?_, ?_⟩
    · intro z hz
      by_cases hzU : z ∈ U
      · have hU_nhds : U ∈ 𝓝 z := hU_open.mem_nhds hzU
        have hg_eq : g =ᶠ[𝓝 z] f := by
          filter_upwards [hU_nhds] with w hw
          simp [g, hw]
        have hf_diffAt : DifferentiableAt ℂ f z :=
          (hUc ▸ hf.diff).differentiableAt hU_nhds
        exact (hf_diffAt.congr_of_eventuallyEq hg_eq).differentiableWithinAt
      · let V : Set ℂ := connectedComponentIn Kᶜ z
        have hV_open : IsOpen V := hK.isClosed.isOpen_compl.connectedComponentIn
        have hV_nhds : V ∈ 𝓝 z := hV_open.mem_nhds (mem_connectedComponentIn hz)
        have hV_disj : ∀ w ∈ V, w ∉ U := by
          intro w hw hwU
          apply hzU
          refine ⟨hz, ?_⟩
          rw [connectedComponentIn_eq hw]
          exact hwU.2
        have hg_eq : g =ᶠ[𝓝 z] fun _ => (0 : ℂ) := by
          filter_upwards [hV_nhds] with w hw
          simp [g, hV_disj w hw]
        exact ((differentiableAt_const (0 : ℂ)).congr_of_eventuallyEq hg_eq).differentiableWithinAt
    · intro z _
      by_cases hzU : z ∈ U
      · simp only [g, hzU, ite_true]
        exact hf.norm_le z (by simpa [hUc] using hzU)
      · simp [g, hzU]
    · obtain ⟨R, _, hR, hKR, _, _⟩ := exists_witness_unboundedComponent hK.isBounded
      have hU_cc : U ∈ cocompact ℂ :=
        mem_cocompact.mpr
          ⟨Metric.closedBall (0 : ℂ) R, isCompact_closedBall (0 : ℂ) R,
            compl_closedBall_subset_unboundedComponent hR hKR⟩
      refine hf.tendsto_infty.congr' ?_
      filter_upwards [hU_cc] with z hz
      simp [g, hz]
  exact norm_le_analyticCapacity hK.isBounded hg_adm

/-- The outer boundary `∂K̂` of a compact set `K ⊆ ℂ` is contained in `K`. -/
theorem frontier_filledHull_subset {K : Set ℂ} (hK : IsCompact K) :
    frontier (filledHull K) ⊆ K := by
  intro z hz
  by_contra hzK
  have hzKc : z ∈ Kᶜ := hzK
  have hU_open : IsOpen (unboundedComponent K) := isOpen_unboundedComponent hK
  rw [filledHull, frontier_compl] at hz
  have hz_clos : z ∈ closure (unboundedComponent K) := hz.1
  have hz_notU : z ∉ unboundedComponent K := by
    rw [frontier, hU_open.interior_eq] at hz
    exact hz.2
  let V : Set ℂ := connectedComponentIn Kᶜ z
  have hV_open : IsOpen V := hK.isClosed.isOpen_compl.connectedComponentIn
  have hzV : z ∈ V := mem_connectedComponentIn hzKc
  obtain ⟨w, hwV, hwU⟩ := (_root_.mem_closure_iff.mp hz_clos) V hV_open hzV
  apply hz_notU
  refine ⟨hzKc, ?_⟩
  rw [connectedComponentIn_eq hwV]
  exact hwU.2

/-- The outer boundary `∂K̂` has the exact same unbounded complementary component as `K`. -/
theorem unboundedComponent_frontier_filledHull {K : Set ℂ} (hK : IsCompact K) :
    unboundedComponent (frontier (filledHull K)) = unboundedComponent K := by
  let U : Set ℂ := unboundedComponent K
  let F : Set ℂ := frontier (filledHull K)
  have hF_sub : F ⊆ K := frontier_filledHull_subset hK
  have hF_comp : IsCompact F := hK.of_isClosed_subset isClosed_frontier hF_sub
  have hU_sub_W : U ⊆ unboundedComponent F := unboundedComponent_anti hF_sub
  refine Subset.antisymm ?_ hU_sub_W
  have hU_open : IsOpen U := isOpen_unboundedComponent hK
  have hFc_eq : Fᶜ = U ∪ (closure U)ᶜ := by
    have hF_eq : F = closure U \ U := by
      change frontier Uᶜ = closure U \ U
      rw [frontier_compl, frontier, hU_open.interior_eq]
    ext z
    rw [mem_compl_iff, hF_eq, Set.mem_sdiff, not_and_or, not_not, mem_union, mem_compl_iff]
    tauto
  have hW_conn : IsConnected (unboundedComponent F) := isConnected_unboundedComponent hF_comp
  have hW_sub : unboundedComponent F ⊆ U ∪ (closure U)ᶜ := by
    intro z hz
    rw [← hFc_eq]
    exact hz.1
  have hU_ne : (unboundedComponent F ∩ U).Nonempty := by
    obtain ⟨z₀, hz₀⟩ := (isConnected_unboundedComponent hK).nonempty
    exact ⟨z₀, hU_sub_W hz₀, hz₀⟩
  intro z hzW
  rcases hW_sub hzW with hzU | hz_not_clos
  · exact hzU
  · exfalso
    have hcompl_ne : (unboundedComponent F ∩ (closure U)ᶜ).Nonempty := ⟨z, hzW, hz_not_clos⟩
    obtain ⟨w, _, hwU, hw_not_clos⟩ :=
      hW_conn.isPreconnected U (closure U)ᶜ hU_open isClosed_closure.isOpen_compl
        hW_sub hU_ne hcompl_ne
    exact hw_not_clos (subset_closure hwU)

/-- The filled hull of the outer boundary `∂K̂` equals `K̂`. -/
theorem filledHull_frontier_filledHull {K : Set ℂ} (hK : IsCompact K) :
    filledHull (frontier (filledHull K)) = filledHull K := by
  change (unboundedComponent (frontier (filledHull K)))ᶜ = (unboundedComponent K)ᶜ
  rw [unboundedComponent_frontier_filledHull hK]

/-- **Step 9(3) Outer-boundary projection invariance of analytic capacity**:
`γ(∂K̂) = γ(K)` for every compact `K ⊆ ℂ`. -/
theorem analyticCapacity_frontier_filledHull {K : Set ℂ} (hK : IsCompact K) :
    analyticCapacity (frontier (filledHull K)) = analyticCapacity K := by
  have hF_comp : IsCompact (frontier (filledHull K)) :=
    hK.of_isClosed_subset isClosed_frontier (frontier_filledHull_subset hK)
  calc
    analyticCapacity (frontier (filledHull K))
        = analyticCapacity (filledHull (frontier (filledHull K))) :=
          (analyticCapacity_filledHull hF_comp).symm
    _ = analyticCapacity (filledHull K) := by
          rw [filledHull_frontier_filledHull hK]
    _ = analyticCapacity K := analyticCapacity_filledHull hK

/-! ### Part 3: Finite Subadditivity Induction and Outer-Limit Passage (Step 9(2)–(3)) -/

/-- **Finite-union subadditivity from binary subadditivity**: if `γ(E ∪ F) ≤ γ(E) + γ(F)` holds
for all compact `E, F ⊆ ℂ`, then `γ(⋃_{i ∈ s} K_i) ≤ ∑_{i ∈ s} γ(K_i)` for every finite index set
`s` and family of compact sets `K_i ⊆ ℂ`. -/
theorem subadditivity_finset_of_binary
    (hbin : ∀ (E F : Set ℂ), IsCompact E → IsCompact F →
      analyticCapacity (E ∪ F) ≤ analyticCapacity E + analyticCapacity F)
    {ι : Type*} (s : Finset ι) (K : ι → Set ℂ) (hK : ∀ i ∈ s, IsCompact (K i)) :
    analyticCapacity (⋃ i ∈ s, K i) ≤ ∑ i ∈ s, analyticCapacity (K i) := by
  classical
  induction s using Finset.induction with
  | empty =>
    simp [analyticCapacity_empty]
  | @insert a s ha ih =>
    have hKa : IsCompact (K a) := hK a (Finset.mem_insert_self a s)
    have hKs : ∀ i ∈ s, IsCompact (K i) := fun i hi => hK i (Finset.mem_insert_of_mem hi)
    have hUs : IsCompact (⋃ i ∈ s, K i) := s.isCompact_biUnion hKs
    have hunion : (⋃ i ∈ insert a s, K i) = K a ∪ (⋃ i ∈ s, K i) := by
      ext z
      simp
    rw [hunion, Finset.sum_insert ha]
    calc
      analyticCapacity (K a ∪ ⋃ i ∈ s, K i)
          ≤ analyticCapacity (K a) + analyticCapacity (⋃ i ∈ s, K i) :=
            hbin (K a) (⋃ i ∈ s, K i) hKa hUs
      _ ≤ analyticCapacity (K a) + ∑ i ∈ s, analyticCapacity (K i) :=
            add_le_add le_rfl (ih hKs)

/-- Finite-union subadditivity for arbitrary finite collections of compact sets, directly
combining `subadditivity_finset_of_binary` with `constant_one_subadditivity_all_compact`. -/
theorem subadditivity_finset_all_compact
    (hd : DiskSzegoHadamardData) (hyr : YounsiRansfordTheorem71)
    {ι : Type*} (s : Finset ι) (K : ι → Set ℂ) (hK : ∀ i ∈ s, IsCompact (K i)) :
    analyticCapacity (⋃ i ∈ s, K i) ≤ ∑ i ∈ s, analyticCapacity (K i) :=
  subadditivity_finset_of_binary
    (fun _ _ hE hF => constant_one_subadditivity_all_compact hd hyr hE hF) s K hK

/-- Decreasing intersection distributes over binary union for antitone sequences of sets. -/
lemma iInter_union_of_antitone {α : Type*} {K L : ℕ → Set α}
    (hK : Antitone K) (hL : Antitone L) :
    (⋂ m, (K m ∪ L m)) = (⋂ m, K m) ∪ (⋂ m, L m) := by
  ext z
  simp only [mem_iInter, mem_union]
  constructor
  · intro h
    by_contra hnot
    push Not at hnot
    obtain ⟨⟨m₁, hm₁⟩, ⟨m₂, hm₂⟩⟩ := hnot
    rcases h (max m₁ m₂) with hKm | hLm
    · exact hm₁ (hK (le_max_left m₁ m₂) hKm)
    · exact hm₂ (hL (le_max_right m₁ m₂) hLm)
  · rintro (hK_all | hL_all) m
    · exact Or.inl (hK_all m)
    · exact Or.inr (hL_all m)

/-- **Outer-limit passage for binary subadditivity**: if `K_m ↘ K` and `L_m ↘ L` are decreasing
sequences of compact sets satisfying `γ(K_m ∪ L_m) ≤ γ(K_m) + γ(L_m)` for all `m`, then
`γ(K ∪ L) ≤ γ(K) + γ(L)`. -/
theorem subadditivity_outer_limit
    {K_seq L_seq : ℕ → Set ℂ} {K L : Set ℂ}
    (hK_comp : ∀ m, IsCompact (K_seq m)) (hK_anti : Antitone K_seq) (hK_eq : (⋂ m, K_seq m) = K)
    (hL_comp : ∀ m, IsCompact (L_seq m)) (hL_anti : Antitone L_seq) (hL_eq : (⋂ m, L_seq m) = L)
    (hsub : ∀ m, analyticCapacity (K_seq m ∪ L_seq m) ≤
      analyticCapacity (K_seq m) + analyticCapacity (L_seq m)) :
    analyticCapacity (K ∪ L) ≤ analyticCapacity K + analyticCapacity L := by
  have hK_tend : Tendsto (fun m => analyticCapacity (K_seq m)) atTop (𝓝 (analyticCapacity K)) := by
    rw [← hK_eq]
    exact analyticCapacity_outer_continuous hK_comp hK_anti
  have hL_tend : Tendsto (fun m => analyticCapacity (L_seq m)) atTop (𝓝 (analyticCapacity L)) := by
    rw [← hL_eq]
    exact analyticCapacity_outer_continuous hL_comp hL_anti
  have hKL_anti : Antitone (fun m => K_seq m ∪ L_seq m) := fun m n hmn =>
    union_subset_union (hK_anti hmn) (hL_anti hmn)
  have hKL_eq : (⋂ m, (K_seq m ∪ L_seq m)) = K ∪ L := by
    rw [iInter_union_of_antitone hK_anti hL_anti, hK_eq, hL_eq]
  have hKL_tend : Tendsto (fun m => analyticCapacity (K_seq m ∪ L_seq m)) atTop
      (𝓝 (analyticCapacity (K ∪ L))) := by
    rw [← hKL_eq]
    exact analyticCapacity_outer_continuous (fun m => (hK_comp m).union (hL_comp m)) hKL_anti
  exact le_of_tendsto_of_tendsto hKL_tend (hK_tend.add hL_tend) (Eventually.of_forall hsub)

/-- **Outer-limit passage for strong submodularity (intersection form)**:
if `A_m ↘ A` and `B_m ↘ B` are decreasing sequences of compact sets with
`γ(A_m ∪ B_m) + γ(A_m ∩ B_m) ≤ γ(A_m) + γ(B_m)` for all `m`, then
`γ(A ∪ B) + γ(A ∩ B) ≤ γ(A) + γ(B)`. -/
theorem strong_submodularity_outer_limit
    {A_seq B_seq : ℕ → Set ℂ} {A B : Set ℂ}
    (hA_comp : ∀ m, IsCompact (A_seq m)) (hA_anti : Antitone A_seq) (hA_eq : (⋂ m, A_seq m) = A)
    (hB_comp : ∀ m, IsCompact (B_seq m)) (hB_anti : Antitone B_seq) (hB_eq : (⋂ m, B_seq m) = B)
    (hsub : ∀ m, analyticCapacity (A_seq m ∪ B_seq m) + analyticCapacity (A_seq m ∩ B_seq m) ≤
      analyticCapacity (A_seq m) + analyticCapacity (B_seq m)) :
    analyticCapacity (A ∪ B) + analyticCapacity (A ∩ B) ≤
      analyticCapacity A + analyticCapacity B := by
  have hA_tend : Tendsto (fun m => analyticCapacity (A_seq m)) atTop (𝓝 (analyticCapacity A)) := by
    rw [← hA_eq]
    exact analyticCapacity_outer_continuous hA_comp hA_anti
  have hB_tend : Tendsto (fun m => analyticCapacity (B_seq m)) atTop (𝓝 (analyticCapacity B)) := by
    rw [← hB_eq]
    exact analyticCapacity_outer_continuous hB_comp hB_anti
  have hU_anti : Antitone (fun m => A_seq m ∪ B_seq m) := fun m n hmn =>
    union_subset_union (hA_anti hmn) (hB_anti hmn)
  have hU_eq : (⋂ m, (A_seq m ∪ B_seq m)) = A ∪ B := by
    rw [iInter_union_of_antitone hA_anti hB_anti, hA_eq, hB_eq]
  have hU_tend : Tendsto (fun m => analyticCapacity (A_seq m ∪ B_seq m)) atTop
      (𝓝 (analyticCapacity (A ∪ B))) := by
    rw [← hU_eq]
    exact analyticCapacity_outer_continuous (fun m => (hA_comp m).union (hB_comp m)) hU_anti
  have hI_anti : Antitone (fun m => A_seq m ∩ B_seq m) := fun m n hmn =>
    inter_subset_inter (hA_anti hmn) (hB_anti hmn)
  have hI_eq : (⋂ m, (A_seq m ∩ B_seq m)) = A ∩ B := by
    rw [iInter_inter_distrib, hA_eq, hB_eq]
  have hI_tend : Tendsto (fun m => analyticCapacity (A_seq m ∩ B_seq m)) atTop
      (𝓝 (analyticCapacity (A ∩ B))) := by
    rw [← hI_eq]
    exact analyticCapacity_outer_continuous (fun m => (hA_comp m).inter (hB_comp m)) hI_anti
  exact le_of_tendsto_of_tendsto (hU_tend.add hI_tend) (hA_tend.add hB_tend)
    (Eventually.of_forall hsub)

/-- **Outer-limit passage for strong submodularity (triple-union form)**:
if `K_m ↘ K`, `L_m ↘ L`, `M_m ↘ M` are decreasing sequences of compact sets with
`γ(K_m ∪ L_m ∪ M_m) + γ(M_m) ≤ γ(K_m ∪ M_m) + γ(L_m ∪ M_m)` for all `m`, then
`γ(K ∪ L ∪ M) + γ(M) ≤ γ(K ∪ M) + γ(L ∪ M)`. -/
theorem strong_submodularity_triple_outer_limit
    {K_seq L_seq M_seq : ℕ → Set ℂ} {K L M : Set ℂ}
    (hK_comp : ∀ m, IsCompact (K_seq m)) (hK_anti : Antitone K_seq) (hK_eq : (⋂ m, K_seq m) = K)
    (hL_comp : ∀ m, IsCompact (L_seq m)) (hL_anti : Antitone L_seq) (hL_eq : (⋂ m, L_seq m) = L)
    (hM_comp : ∀ m, IsCompact (M_seq m)) (hM_anti : Antitone M_seq) (hM_eq : (⋂ m, M_seq m) = M)
    (hsub : ∀ m, analyticCapacity (K_seq m ∪ L_seq m ∪ M_seq m) + analyticCapacity (M_seq m) ≤
      analyticCapacity (K_seq m ∪ M_seq m) + analyticCapacity (L_seq m ∪ M_seq m)) :
    analyticCapacity (K ∪ L ∪ M) + analyticCapacity M ≤
      analyticCapacity (K ∪ M) + analyticCapacity (L ∪ M) := by
  have hKM_anti : Antitone (fun m => K_seq m ∪ M_seq m) := fun m n hmn =>
    union_subset_union (hK_anti hmn) (hM_anti hmn)
  have hLM_anti : Antitone (fun m => L_seq m ∪ M_seq m) := fun m n hmn =>
    union_subset_union (hL_anti hmn) (hM_anti hmn)
  have hKL_anti : Antitone (fun m => K_seq m ∪ L_seq m) := fun m n hmn =>
    union_subset_union (hK_anti hmn) (hL_anti hmn)
  have hKLM_anti : Antitone (fun m => K_seq m ∪ L_seq m ∪ M_seq m) := fun m n hmn =>
    union_subset_union (hKL_anti hmn) (hM_anti hmn)
  have hM_tend : Tendsto (fun m => analyticCapacity (M_seq m)) atTop (𝓝 (analyticCapacity M)) := by
    rw [← hM_eq]
    exact analyticCapacity_outer_continuous hM_comp hM_anti
  have hKM_tend : Tendsto (fun m => analyticCapacity (K_seq m ∪ M_seq m)) atTop
      (𝓝 (analyticCapacity (K ∪ M))) := by
    have heq : (⋂ m, (K_seq m ∪ M_seq m)) = K ∪ M := by
      rw [iInter_union_of_antitone hK_anti hM_anti, hK_eq, hM_eq]
    rw [← heq]
    exact analyticCapacity_outer_continuous (fun m => (hK_comp m).union (hM_comp m)) hKM_anti
  have hLM_tend : Tendsto (fun m => analyticCapacity (L_seq m ∪ M_seq m)) atTop
      (𝓝 (analyticCapacity (L ∪ M))) := by
    have heq : (⋂ m, (L_seq m ∪ M_seq m)) = L ∪ M := by
      rw [iInter_union_of_antitone hL_anti hM_anti, hL_eq, hM_eq]
    rw [← heq]
    exact analyticCapacity_outer_continuous (fun m => (hL_comp m).union (hM_comp m)) hLM_anti
  have hKLM_tend : Tendsto (fun m => analyticCapacity (K_seq m ∪ L_seq m ∪ M_seq m)) atTop
      (𝓝 (analyticCapacity (K ∪ L ∪ M))) := by
    have heq : (⋂ m, (K_seq m ∪ L_seq m ∪ M_seq m)) = K ∪ L ∪ M := by
      rw [iInter_union_of_antitone hKL_anti hM_anti, iInter_union_of_antitone hK_anti hL_anti,
        hK_eq, hL_eq, hM_eq]
    rw [← heq]
    exact analyticCapacity_outer_continuous
      (fun m => ((hK_comp m).union (hL_comp m)).union (hM_comp m)) hKLM_anti
  exact le_of_tendsto_of_tendsto (hKLM_tend.add hM_tend) (hKM_tend.add hLM_tend)
    (Eventually.of_forall hsub)

/-- Upper bound via filled hulls: `γ(E ∪ F) ≤ γ(Ê ∪ F̂)` for all compact `E, F ⊆ ℂ`. -/
theorem subadditivity_via_filledHull {E F : Set ℂ} (hE : IsCompact E) (hF : IsCompact F) :
    analyticCapacity (E ∪ F) ≤ analyticCapacity (filledHull E ∪ filledHull F) :=
  analyticCapacity_mono
    (union_subset_union (subset_filledHull hE) (subset_filledHull hF))
    ((isCompact_filledHull hE).union (isCompact_filledHull hF)).isBounded

/-- Subadditivity for `E ∪ F` follows immediately from subadditivity for the filled hulls
`Ê ∪ F̂`, since `γ(Ê) = γ(E)` and `γ(F̂) = γ(F)`. -/
theorem subadditivity_of_filledHull_subadditivity {E F : Set ℂ}
    (hE : IsCompact E) (hF : IsCompact F)
    (hsub : analyticCapacity (filledHull E ∪ filledHull F) ≤
      analyticCapacity (filledHull E) + analyticCapacity (filledHull F)) :
    analyticCapacity (E ∪ F) ≤ analyticCapacity E + analyticCapacity F := by
  calc
    analyticCapacity (E ∪ F)
        ≤ analyticCapacity (filledHull E ∪ filledHull F) :=
          subadditivity_via_filledHull hE hF
    _ ≤ analyticCapacity (filledHull E) + analyticCapacity (filledHull F) := hsub
    _ = analyticCapacity E + analyticCapacity F := by
          rw [analyticCapacity_filledHull hE, analyticCapacity_filledHull hF]

/-- Disjoint filled hulls of compact sets admit disjoint open neighborhoods separating them
(and in particular separating `E` and `F`). -/
theorem exists_disjoint_open_nbhd_filledHull {E F : Set ℂ}
    (hE : IsCompact E) (hF : IsCompact F)
    (hdisj : Disjoint (filledHull E) (filledHull F)) :
    ∃ U V : Set ℂ, IsOpen U ∧ IsOpen V ∧ filledHull E ⊆ U ∧ filledHull F ⊆ V ∧ Disjoint U V :=
  normal_separation (isCompact_filledHull hE).isClosed (isCompact_filledHull hF).isClosed hdisj

/-- **Outer continuity along closed `1/(m+1)`-thickenings**: for every compact `K ⊆ ℂ`,
`γ(cthickening (1 / (m + 1)) K) → γ(K)` as `m → ∞`. -/
theorem analyticCapacity_outer_continuous_cthickening {K : Set ℂ} (hK : IsCompact K) :
    Tendsto (fun m : ℕ => analyticCapacity (Metric.cthickening (1 / ((m : ℝ) + 1)) K))
      atTop (𝓝 (analyticCapacity K)) := by
  let K_seq : ℕ → Set ℂ := fun m => Metric.cthickening (1 / ((m : ℝ) + 1)) K
  have hK_comp : ∀ m, IsCompact (K_seq m) := fun m =>
    isCompact_of_isClosed_isBounded isClosed_cthickening hK.isBounded.cthickening
  have hK_anti : Antitone K_seq := by
    intro m n hmn
    refine Metric.cthickening_mono ?_ K
    have hpos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hle : (m : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hmn 1
    exact one_div_le_one_div_of_le hpos hle
  have hK_inter : (⋂ m, K_seq m) = K := by
    let s : Set ℝ := Set.range (fun m : ℕ => (1 : ℝ) / ((m : ℝ) + 1))
    have hs : ∀ ε : ℝ, 0 < ε → (s ∩ Ioc 0 ε).Nonempty := by
      intro ε hε
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
      exact ⟨1 / ((m : ℝ) + 1), ⟨m, rfl⟩, by positivity, hm.le⟩
    have hclos := Metric.closure_eq_iInter_cthickening' K s hs
    rw [hK.isClosed.closure_eq] at hclos
    rw [hclos]
    ext z
    simp [K_seq, s]
  have htend := analyticCapacity_outer_continuous hK_comp hK_anti
  rwa [hK_inter] at htend

end AnalyticCapacitySubadditivity
