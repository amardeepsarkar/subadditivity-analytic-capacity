import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Compactness.SigmaCompact
import Mathlib.Topology.Order.MonotoneConvergence
import AnalyticCapacitySubadditivity.Defs

/-!
# Montel's Theorem, Existence of Ahlfors Functions, and Outer Continuity of Analytic Capacity

This module proves three foundational compactness and regularity theorems for analytic capacity
unconditionally from Mathlib4:
1. `montel_bounded_holomorphic`: Montel's normal family theorem for uniformly bounded sequences
   of holomorphic functions on open subsets of `ℂ`.
2. `exists_ahlfors_function`: existence of an extremal Ahlfors function attaining `γ(K)` for
   every compact set `K ⊆ ℂ`.
3. `analyticCapacity_outer_continuous`: outer continuity `γ(K_m) → γ(⋂ m, K_m)` for every
   decreasing sequence of compact sets `K_m ⊆ ℂ`.
-/

open Complex Metric Set Filter Topology
open scoped Real BoundedContinuousFunction

namespace AnalyticCapacitySubadditivity

/-! ### Part 1: Montel's Normal Family Theorem -/

/-- On a single compact subset `K ⊆ U` of an open set `U ⊆ ℂ`, any uniformly bounded sequence of
holomorphic functions on `U` admits a subsequence converging uniformly on `K`. -/
private lemma exists_subseq_tendstoUniformlyOn_compact {U K : Set ℂ} (hU : IsOpen U)
    (hK : IsCompact K) (hKU : K ⊆ U) {M : ℝ} (hM : 0 ≤ M)
    {f : ℕ → ℂ → ℂ} (hf_diff : ∀ n, DifferentiableOn ℂ (f n) U)
    (hf_bdd : ∀ n, ∀ z ∈ U, ‖f n z‖ ≤ M) :
    ∃ (φ : ℕ → ℕ) (g : ℂ → ℂ), StrictMono φ ∧
      TendstoUniformlyOn (fun k => f (φ k)) g atTop K := by
  obtain ⟨δ, hδ, hKδ⟩ := hK.exists_cthickening_subset_open hU hKU
  set r : ℝ := δ / 2
  have hr : 0 < r := half_pos hδ
  -- For every `z ∈ K` and `w ∈ ball z r`, `closedBall w r ⊆ U`.
  have hcb_sub : ∀ z ∈ K, ∀ w ∈ ball z r, closedBall w r ⊆ U := by
    intro z hz w hw ζ hζ
    apply hKδ
    apply closedBall_subset_cthickening hz δ
    rw [mem_closedBall] at hζ ⊢
    rw [mem_ball] at hw
    have htri : dist ζ z ≤ dist ζ w + dist w z := dist_triangle ζ w z
    have hr2 : r + r = δ := add_halves δ
    linarith
  -- Uniform local Lipschitz estimate via Cauchy's derivative bound and MVT on `ball z r`.
  have hlip : ∀ n, ∀ z ∈ K, ∀ w ∈ ball z r,
      dist (f n z) (f n w) ≤ (M / r) * dist w z := by
    intro n z hz w hw
    have hdiff_ball : ∀ u ∈ ball z r, DifferentiableAt ℂ (f n) u := fun u hu =>
      (hf_diff n).differentiableAt
        (hU.mem_nhds (hcb_sub z hz u hu (mem_closedBall_self hr.le)))
    have hderiv_bdd : ∀ u ∈ ball z r, ‖deriv (f n) u‖ ≤ M / r := by
      intro u hu
      have hsub := hcb_sub z hz u hu
      rw [← Complex.cderiv_eq_deriv hU (hf_diff n) hr hsub]
      exact Complex.norm_cderiv_le hr fun ζ hζ =>
        hf_bdd n ζ (hsub (sphere_subset_closedBall hζ))
    have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le hdiff_ball hderiv_bdd
      (convex_ball z r) (mem_ball_self hr) hw
    rw [dist_comm, dist_eq_norm, dist_eq_norm]
    exact hmvt
  -- Package restrictions to `↥K` as bounded continuous functions and apply Arzelà–Ascoli.
  have : CompactSpace ↥K := isCompact_iff_compactSpace.mp hK
  let F : ℕ → (↥K →ᵇ ℂ) := fun n =>
    BoundedContinuousFunction.mkOfCompact
      ⟨fun x : ↥K => f n x, (hf_diff n).continuousOn.mono hKU |>.domRestrict⟩
  have hF_apply : ∀ n (x : ↥K), F n x = f n x := fun _ _ => rfl
  let A : Set (↥K →ᵇ ℂ) := Set.range F
  have hA_in : ∀ (h : ↥K →ᵇ ℂ) (x : ↥K), h ∈ A → h x ∈ closedBall (0 : ℂ) M := by
    rintro h x ⟨n, rfl⟩
    rw [hF_apply, mem_closedBall, dist_zero_right]
    exact hf_bdd n x (hKU x.2)
  have hA_equi : Equicontinuous ((↑) : A → ↥K → ℂ) := by
    intro x₀
    rw [Metric.equicontinuousAt_iff]
    intro ε hε
    have hCpos : 0 < M / r + 1 := by positivity
    refine ⟨min r (ε / (M / r + 1)), lt_min hr (div_pos hε hCpos), ?_⟩
    intro x hx ⟨h, hh⟩
    rcases hh with ⟨n, rfl⟩
    change dist (F n x₀) (F n x) < ε
    rw [hF_apply, hF_apply]
    have hx_dist : dist (x : ℂ) (x₀ : ℂ) < r := lt_of_lt_of_le hx (min_le_left _ _)
    have hx_eps : dist (x : ℂ) (x₀ : ℂ) < ε / (M / r + 1) :=
      lt_of_lt_of_le hx (min_le_right _ _)
    have hbound := hlip n x₀ x₀.2 x hx_dist
    have hnonneg : 0 ≤ M / r := div_nonneg hM hr.le
    calc
      dist (f n x₀) (f n x) ≤ (M / r) * dist (x : ℂ) (x₀ : ℂ) := hbound
      _ ≤ (M / r) * (ε / (M / r + 1)) :=
        mul_le_mul_of_nonneg_left hx_eps.le hnonneg
      _ < (M / r + 1) * (ε / (M / r + 1)) :=
        mul_lt_mul_of_pos_right (lt_add_one (M / r)) (div_pos hε hCpos)
      _ = ε := mul_div_cancel₀ ε hCpos.ne'
  have hcompact : IsCompact (closure A) :=
    BoundedContinuousFunction.arzela_ascoli (closedBall (0 : ℂ) M)
      (isCompact_closedBall (0 : ℂ) M) A hA_in hA_equi
  obtain ⟨g_bcf, _, φ, hφ_mono, hφ_tend⟩ :=
    hcompact.tendsto_subseq (fun n => subset_closure ⟨n, rfl⟩)
  rw [BoundedContinuousFunction.tendsto_iff_tendstoUniformly] at hφ_tend
  classical
  let g : ℂ → ℂ := fun z => if hz : z ∈ K then g_bcf ⟨z, hz⟩ else 0
  refine ⟨φ, g, hφ_mono, ?_⟩
  rw [Metric.tendstoUniformlyOn_iff]
  rw [Metric.tendstoUniformly_iff] at hφ_tend
  intro ε hε
  filter_upwards [hφ_tend ε hε] with k hk z hz
  have hgz : g z = g_bcf ⟨z, hz⟩ := by simp [g, hz]
  rw [hgz]
  exact hk ⟨z, hz⟩

/-- Eventual Montel normal family theorem: if on every compact `K ⊆ U` the sequence `f_n` is
eventually holomorphic and bounded by `M` on an open neighborhood of `K`, then `f` has a
subsequence converging locally uniformly on `U` to a holomorphic function bounded by `M`. -/
theorem montel_eventually_bounded_holomorphic {U : Set ℂ} (hU : IsOpen U) {M : ℝ}
    {f : ℕ → ℂ → ℂ}
    (hf_ev : ∀ K ⊆ U, IsCompact K →
      ∃ (V : Set ℂ) (N : ℕ), IsOpen V ∧ K ⊆ V ∧
        (∀ n ≥ N, DifferentiableOn ℂ (f n) V) ∧
        (∀ n ≥ N, ∀ z ∈ V, ‖f n z‖ ≤ M)) :
    ∃ (φ : ℕ → ℕ) (g : ℂ → ℂ), StrictMono φ ∧
      DifferentiableOn ℂ g U ∧ (∀ z ∈ U, ‖g z‖ ≤ M) ∧
      TendstoLocallyUniformlyOn (fun k => f (φ k)) g atTop U := by
  rcases U.eq_empty_or_nonempty with rfl | ⟨z₀, hz₀⟩
  · refine ⟨id, fun _ => 0, strictMono_id, differentiableOn_const 0, fun _ h => h.elim, ?_⟩
    simp [TendstoLocallyUniformlyOn]
  -- Since `U` is nonempty, `0 ≤ M`.
  have hM : 0 ≤ M := by
    obtain ⟨V, N, _, hsub, _, hbdd⟩ :=
      hf_ev {z₀} (singleton_subset_iff.mpr hz₀) isCompact_singleton
    exact le_trans (norm_nonneg (f N z₀)) (hbdd N le_rfl z₀ (hsub (mem_singleton z₀)))
  -- Compact exhaustion of the open subset `U ⊆ ℂ`.
  have : LocallyCompactSpace ↥U := hU.locallyCompactSpace
  let E : CompactExhaustion ↥U := CompactExhaustion.choice ↥U
  let K : ℕ → Set ℂ := fun m => ((↑) : ↥U → ℂ) '' (E m)
  have hK_comp : ∀ m, IsCompact (K m) := fun m =>
    (E.isCompact m).image continuous_subtype_val
  have hK_sub : ∀ m, K m ⊆ U := fun m => by
    rintro _ ⟨x, _, rfl⟩
    exact x.2
  have hK_cover : ∀ C ⊆ U, IsCompact C → ∃ m, C ⊆ K m := by
    intro C hCU hC
    let C' : Set ↥U := ((↑) : ↥U → ℂ) ⁻¹' C
    have hC'_img : ((↑) : ↥U → ℂ) '' C' = C := by
      ext z
      simp only [C', mem_image, mem_preimage, Subtype.exists]
      exact ⟨fun ⟨w, _, hwC, hwz⟩ => hwz ▸ hwC, fun hz => ⟨z, hCU hz, hz, rfl⟩⟩
    have hC'_comp : IsCompact C' := by
      rw [Topology.IsInducing.subtypeVal.isCompact_iff, hC'_img]
      exact hC
    obtain ⟨m, hm⟩ := E.exists_superset_of_isCompact hC'_comp
    refine ⟨m, ?_⟩
    rw [← hC'_img]
    exact image_mono hm
  -- Refinement step: given any strictly monotone `ψ`, extract a further subsequence converging
  -- uniformly on `K m`.
  have hstep_exists : ∀ (m : ℕ) (ψ : ℕ → ℕ), StrictMono ψ →
      ∃ (τ : ℕ → ℕ) (g_m : ℂ → ℂ), StrictMono τ ∧
        TendstoUniformlyOn (fun k => f (ψ (τ k))) g_m atTop (K m) := by
    intro m ψ hψ
    obtain ⟨V, N, hV, hKV, hdiff, hbdd⟩ := hf_ev (K m) (hK_sub m) (hK_comp m)
    have hshift_ge : ∀ k : ℕ, N ≤ ψ (k + N) := fun k =>
      le_trans (Nat.le_add_left N k) (hψ.id_le (k + N))
    obtain ⟨σ, g_m, hσ, hconv⟩ :=
      exists_subseq_tendstoUniformlyOn_compact hV (hK_comp m) hKV hM
        (f := fun k => f (ψ (k + N)))
        (fun k => hdiff (ψ (k + N)) (hshift_ge k))
        (fun k z hz => hbdd (ψ (k + N)) (hshift_ge k) z hz)
    refine ⟨fun k => σ k + N, g_m, fun a b hab => Nat.add_lt_add_right (hσ hab) N, hconv⟩
  -- Build a nested sequence of strictly monotone index maps by recursion on `m`.
  let step : ℕ → { ψ : ℕ → ℕ // StrictMono ψ } → { ψ : ℕ → ℕ // StrictMono ψ } :=
    fun m p =>
      let τ := Classical.choose (hstep_exists m p.1 p.2)
      let hτ : StrictMono τ := (Classical.choose_spec (Classical.choose_spec
        (hstep_exists m p.1 p.2))).1
      ⟨p.1 ∘ τ, p.2.comp hτ⟩
  let recSeq : ℕ → { ψ : ℕ → ℕ // StrictMono ψ } := fun m =>
    Nat.recOn m (step 0 ⟨id, strictMono_id⟩) (fun m prev => step (m + 1) prev)
  let ψ : ℕ → ℕ → ℕ := fun m => (recSeq m).1
  have hψ_mono : ∀ m, StrictMono (ψ m) := fun m => (recSeq m).2
  have hψ_succ : ∀ m, ∃ τ : ℕ → ℕ, StrictMono τ ∧ ψ (m + 1) = ψ m ∘ τ := by
    intro m
    let τ := Classical.choose (hstep_exists (m + 1) (recSeq m).1 (recSeq m).2)
    have hτ : StrictMono τ := (Classical.choose_spec (Classical.choose_spec
      (hstep_exists (m + 1) (recSeq m).1 (recSeq m).2))).1
    exact ⟨τ, hτ, rfl⟩
  have hψ_le : ∀ m n, m ≤ n → ∃ τ : ℕ → ℕ, StrictMono τ ∧ ψ n = ψ m ∘ τ := by
    intro m n hmn
    induction hmn with
    | refl => exact ⟨id, strictMono_id, rfl⟩
    | @step k _ ih =>
      obtain ⟨τ₁, hτ₁, heq₁⟩ := ih
      obtain ⟨τ₂, hτ₂, heq₂⟩ := hψ_succ k
      exact ⟨τ₁ ∘ τ₂, hτ₁.comp hτ₂, by rw [heq₂, heq₁]; rfl⟩
  have hψ_conv : ∀ m, ∃ g_m : ℂ → ℂ,
      TendstoUniformlyOn (fun k => f (ψ m k)) g_m atTop (K m) := by
    intro m
    cases m with
    | zero =>
      let hspec := Classical.choose_spec (hstep_exists 0 id strictMono_id)
      exact ⟨Classical.choose hspec, (Classical.choose_spec hspec).2⟩
    | succ m =>
      let hspec := Classical.choose_spec (hstep_exists (m + 1) (recSeq m).1 (recSeq m).2)
      exact ⟨Classical.choose hspec, (Classical.choose_spec hspec).2⟩
  -- Diagonal subsequence `φ k := ψ k k`.
  let φ : ℕ → ℕ := fun k => ψ k k
  have hφ_mono : StrictMono φ := by
    refine strictMono_nat_of_lt_succ fun k => ?_
    obtain ⟨τ, hτ, heq⟩ := hψ_succ k
    show ψ k k < ψ (k + 1) (k + 1)
    rw [heq, Function.comp_apply]
    exact hψ_mono k (lt_of_lt_of_le (Nat.lt_succ_self k) (hτ.id_le (k + 1)))
  -- Define the limit function `g` pointwise via `limUnder`.
  let g : ℂ → ℂ := fun z => limUnder atTop (fun k => f (φ k) z)
  -- For every `m`, `f (φ k)` converges uniformly to `g` on `K m`.
  have hconv_Km : ∀ m, TendstoUniformlyOn (fun k => f (φ k)) g atTop (K m) := by
    intro m
    obtain ⟨g_m, hgm⟩ := hψ_conv m
    have hdiag_gm : TendstoUniformlyOn (fun k => f (φ k)) g_m atTop (K m) := by
      rw [Metric.tendstoUniformlyOn_iff] at hgm ⊢
      intro ε hε
      obtain ⟨J, hJ⟩ := eventually_atTop.mp (hgm ε hε)
      refine eventually_atTop.mpr ⟨max m J, fun k hk z hz => ?_⟩
      obtain ⟨τ, hτ, heq⟩ := hψ_le m k (le_trans (le_max_left m J) hk)
      have hjk : J ≤ τ k :=
        le_trans (le_trans (le_max_right m J) hk) (hτ.id_le k)
      have hφk : φ k = ψ m (τ k) := congr_fun heq k
      rw [hφk]
      exact hJ (τ k) hjk z hz
    refine hdiag_gm.congr_right fun z hz => ?_
    exact (hdiag_gm.tendsto_at hz).limUnder_eq.symm
  -- Locally uniform convergence on `U`.
  have hloc : TendstoLocallyUniformlyOn (fun k => f (φ k)) g atTop U := by
    rw [tendstoLocallyUniformlyOn_iff_forall_isCompact hU]
    intro C hCU hC
    obtain ⟨m, hm⟩ := hK_cover C hCU hC
    exact (hconv_Km m).mono hm
  -- Pointwise norm bound `‖g z‖ ≤ M` on `U`.
  have hg_bdd : ∀ z ∈ U, ‖g z‖ ≤ M := by
    intro z hz
    obtain ⟨V, N, _, hsub, _, hbdd⟩ :=
      hf_ev {z} (singleton_subset_iff.mpr hz) isCompact_singleton
    have htend_norm : Tendsto (fun k => ‖f (φ k) z‖) atTop (𝓝 ‖g z‖) :=
      (hloc.tendsto_at hz).norm
    refine le_of_tendsto htend_norm ?_
    refine eventually_atTop.mpr ⟨N, fun k hk => ?_⟩
    exact hbdd (φ k) (le_trans hk (hφ_mono.id_le k)) z (hsub (mem_singleton z))
  -- Holomorphicity of `g` on `U`.
  have hg_diff : DifferentiableOn ℂ g U := by
    intro z hz
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU z hz
    have hcb_sub : closedBall z (r / 2) ⊆ U :=
      (closedBall_subset_ball (half_lt_self hr)).trans hball
    obtain ⟨V, N, _, hsubV, hdiffV, _⟩ :=
      hf_ev (closedBall z (r / 2)) hcb_sub (isCompact_closedBall z (r / 2))
    have hW_open : IsOpen (ball z (r / 2)) := isOpen_ball
    have hW_sub_cb : ball z (r / 2) ⊆ closedBall z (r / 2) := ball_subset_closedBall
    have hW_sub_U : ball z (r / 2) ⊆ U := hW_sub_cb.trans hcb_sub
    have hW_sub_V : ball z (r / 2) ⊆ V := hW_sub_cb.trans hsubV
    have hdiff_W : DifferentiableOn ℂ g (ball z (r / 2)) := by
      refine (hloc.mono hW_sub_U).differentiableOn ?_ hW_open
      refine eventually_atTop.mpr ⟨N, fun k hk => ?_⟩
      exact (hdiffV (φ k) (le_trans hk (hφ_mono.id_le k))).mono hW_sub_V
    exact (hdiff_W.differentiableAt
      (hW_open.mem_nhds (mem_ball_self (half_pos hr)))).differentiableWithinAt
  exact ⟨φ, g, hφ_mono, hg_diff, hg_bdd, hloc⟩

/-- **Montel's Normal Family Theorem**: any uniformly bounded sequence of holomorphic functions on
an open set `U ⊆ ℂ` has a subsequence converging locally uniformly on `U` to a holomorphic
function with the same uniform bound. -/
theorem montel_bounded_holomorphic {U : Set ℂ} (hU : IsOpen U) {M : ℝ}
    {f : ℕ → ℂ → ℂ} (hf_diff : ∀ n, DifferentiableOn ℂ (f n) U)
    (hf_bdd : ∀ n, ∀ z ∈ U, ‖f n z‖ ≤ M) :
    ∃ (φ : ℕ → ℕ) (g : ℂ → ℂ), StrictMono φ ∧
      DifferentiableOn ℂ g U ∧ (∀ z ∈ U, ‖g z‖ ≤ M) ∧
      TendstoLocallyUniformlyOn (fun k => f (φ k)) g atTop U :=
  montel_eventually_bounded_holomorphic hU fun _ hKU _ =>
    ⟨U, 0, hU, hKU, fun n _ => hf_diff n, fun n _ z hz => hf_bdd n z hz⟩

/-! ### Part 2: Exterior Cauchy Representation & Existence of Ahlfors Functions -/

/-- Exterior Cauchy integral representation: if `K ⊆ ball 0 R` (`R > 0`), `f` is holomorphic on
`Kᶜ`, and `f(ζ) → 0` as `ζ → ∞`, then for every `z` with `R < ‖z‖`,
`f z = (2πi)⁻¹ ∮_{C(0, R)} f(ζ) / (z - ζ) dζ`. -/
lemma cauchy_exterior_integral {K : Set ℂ} {f : ℂ → ℂ} {R : ℝ}
    (hR : 0 < R) (hK : K ⊆ ball (0 : ℂ) R)
    (hf : DifferentiableOn ℂ f Kᶜ)
    (hzero : Tendsto f (cocompact ℂ) (𝓝 0))
    {z : ℂ} (hz : R < ‖z‖) :
    f z = (2 * ↑π * I)⁻¹ • (∮ ζ in C(0, R), f ζ / (z - ζ)) := by
  have hmem_compl : ∀ w : ℂ, R ≤ ‖w‖ → w ∈ Kᶜ := fun w hw hk => by
    have hlt : ‖w‖ < R := by simpa [mem_ball, dist_zero_right] using hK hk
    linarith
  have hdiffAt : ∀ w : ℂ, R < ‖w‖ → DifferentiableAt ℂ f w := fun w hw => by
    have hsub : (closedBall (0 : ℂ) R)ᶜ ⊆ Kᶜ := fun u hu => by
      have hgt : R < ‖u‖ := by simpa [mem_closedBall, dist_zero_right, not_le] using hu
      exact hmem_compl u hgt.le
    have hmem : w ∈ (closedBall (0 : ℂ) R)ᶜ := by
      simpa [mem_closedBall, dist_zero_right, not_le] using hw
    exact (hf.mono hsub).differentiableAt (isClosed_closedBall.isOpen_compl.mem_nhds hmem)
  have hfz_diff : DifferentiableAt ℂ f z := hdiffAt z hz
  have h2piI : (2 * ↑π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
  -- For every `M > ‖z‖`, apply Cauchy–Goursat on the annulus `R ≤ ‖ζ‖ ≤ M` to `dslope f z`.
  have hann : ∀ M : ℝ, ‖z‖ < M →
      (2 * ↑π * I)⁻¹ • (∮ ζ in C(0, M), f ζ / (ζ - z)) =
        f z + (2 * ↑π * I)⁻¹ • (∮ ζ in C(0, R), f ζ / (ζ - z)) := by
    intro M hM
    have hRM : R < M := lt_trans hz hM
    have hMpos : 0 < M := lt_trans hR hRM
    have hann_sub : closedBall (0 : ℂ) M \ ball (0 : ℂ) R ⊆ Kᶜ := fun w hw =>
      hmem_compl w (by simpa [mem_ball, dist_zero_right, not_lt] using hw.2)
    have hopen_ann : IsOpen (ball (0 : ℂ) M \ closedBall (0 : ℂ) R) :=
      isOpen_ball.sdiff isClosed_closedBall
    have hnhds_z : closedBall (0 : ℂ) M \ ball (0 : ℂ) R ∈ 𝓝 z := by
      refine Filter.mem_of_superset (hopen_ann.mem_nhds ?_) ?_
      · exact ⟨by simpa [mem_ball, dist_zero_right] using hM,
               by simpa [mem_closedBall, dist_zero_right, not_le] using hz⟩
      · intro w hw
        exact ⟨ball_subset_closedBall hw.1, fun hb => hw.2 (ball_subset_closedBall hb)⟩
    have hc_dslope : ContinuousOn (dslope f z) (closedBall (0 : ℂ) M \ ball (0 : ℂ) R) :=
      (continuousOn_dslope hnhds_z).mpr ⟨(hf.mono hann_sub).continuousOn, hfz_diff⟩
    have hd_dslope : ∀ ζ ∈ (ball (0 : ℂ) M \ closedBall (0 : ℂ) R) \ {z},
        DifferentiableAt ℂ (dslope f z) ζ := by
      intro ζ hζ
      have hne : ζ ≠ z := hζ.2
      have hgt : R < ‖ζ‖ := by
        simpa [mem_closedBall, dist_zero_right, not_le] using hζ.1.2
      exact (differentiableAt_dslope_of_ne hne).mpr (hdiffAt ζ hgt)
    have heq_ann :
        (∮ ζ in C(0, M), dslope f z ζ) = (∮ ζ in C(0, R), dslope f z ζ) :=
      Complex.circleIntegral_eq_of_differentiable_on_annulus_off_countable
        hR hRM.le (countable_singleton z) hc_dslope hd_dslope
    -- Rewrite the inner integral on `C(0, R)`.
    have hne_R : ∀ ζ ∈ sphere (0 : ℂ) R, ζ - z ≠ 0 := by
      intro ζ hζ h0
      have : ‖ζ‖ = ‖z‖ := by rw [sub_eq_zero.mp h0]
      have hζR : ‖ζ‖ = R := by simpa [mem_sphere, dist_zero_right] using hζ
      linarith
    have hint_R1 : CircleIntegrable (fun ζ => f ζ / (ζ - z)) 0 R := by
      refine ((hf.mono fun ζ hζ => hmem_compl ζ ?_).continuousOn.div
        (continuousOn_id.sub continuousOn_const) hne_R).circleIntegrable hR.le
      have hζR : ‖ζ‖ = R := by simpa [mem_sphere, dist_zero_right] using hζ
      linarith
    have hint_R2 : CircleIntegrable (fun ζ => f z / (ζ - z)) 0 R :=
      (continuousOn_const.div (continuousOn_id.sub continuousOn_const) hne_R).circleIntegrable hR.le
    have hzero_R : (∮ ζ in C(0, R), f z / (ζ - z)) = 0 := by
      have hne_cb : ∀ ζ ∈ closedBall (0 : ℂ) R, ζ - z ≠ 0 := by
        intro ζ hζ h0
        have : ‖ζ‖ = ‖z‖ := by rw [sub_eq_zero.mp h0]
        have hζR : ‖ζ‖ ≤ R := by simpa [mem_closedBall, dist_zero_right] using hζ
        linarith
      refine Complex.circleIntegral_eq_zero_of_differentiable_on_off_countable hR.le
        countable_empty (continuousOn_const.div (continuousOn_id.sub continuousOn_const) hne_cb) ?_
      intro ζ hζ
      exact (differentiableAt_const _).div (differentiableAt_id.sub_const z)
        (hne_cb ζ (ball_subset_closedBall hζ.1))
    have hinner : (∮ ζ in C(0, R), dslope f z ζ) = (∮ ζ in C(0, R), f ζ / (ζ - z)) := by
      have hcongr : (∮ ζ in C(0, R), dslope f z ζ) =
          (∮ ζ in C(0, R), (f ζ / (ζ - z) - f z / (ζ - z))) := by
        refine circleIntegral.integral_congr hR.le fun ζ hζ => ?_
        have hne : ζ ≠ z := sub_ne_zero.mp (hne_R ζ hζ)
        rw [dslope_of_ne f hne, slope_def_field, sub_div]
      rw [hcongr, circleIntegral.integral_sub hint_R1 hint_R2, hzero_R, sub_zero]
    -- Rewrite the outer integral on `C(0, M)`.
    have hne_M : ∀ ζ ∈ sphere (0 : ℂ) M, ζ - z ≠ 0 := by
      intro ζ hζ h0
      have : ‖ζ‖ = ‖z‖ := by rw [sub_eq_zero.mp h0]
      have hζM : ‖ζ‖ = M := by simpa [mem_sphere, dist_zero_right] using hζ
      linarith
    have hint_M1 : CircleIntegrable (fun ζ => f ζ / (ζ - z)) 0 M := by
      refine ((hf.mono fun ζ hζ => hmem_compl ζ ?_).continuousOn.div
        (continuousOn_id.sub continuousOn_const) hne_M).circleIntegrable hMpos.le
      have hζM : ‖ζ‖ = M := by simpa [mem_sphere, dist_zero_right] using hζ
      linarith
    have hint_M2 : CircleIntegrable (fun ζ => f z / (ζ - z)) 0 M :=
      (continuousOn_const.div (continuousOn_id.sub continuousOn_const) hne_M).circleIntegrable
        hMpos.le
    have hcauchy_M : (∮ ζ in C(0, M), f z / (ζ - z)) = (2 * ↑π * I) • f z := by
      have h1 : (∮ ζ in C(0, M), (ζ - z)⁻¹ • f z) = (2 * ↑π * I) • f z :=
        Complex.circleIntegral_sub_inv_smul_of_differentiable_on_off_countable
          countable_empty (by simpa [mem_ball, dist_zero_right] using hM)
          continuousOn_const (fun _ _ => differentiableAt_const (f z))
      convert h1 using 1
      refine circleIntegral.integral_congr hMpos.le fun ζ _ => ?_
      simp [div_eq_inv_mul, smul_eq_mul, mul_comm]
    have houter : (∮ ζ in C(0, M), dslope f z ζ) =
        (∮ ζ in C(0, M), f ζ / (ζ - z)) - (2 * ↑π * I) • f z := by
      have hcongr : (∮ ζ in C(0, M), dslope f z ζ) =
          (∮ ζ in C(0, M), (f ζ / (ζ - z) - f z / (ζ - z))) := by
        refine circleIntegral.integral_congr hMpos.le fun ζ hζ => ?_
        have hne : ζ ≠ z := sub_ne_zero.mp (hne_M ζ hζ)
        rw [dslope_of_ne f hne, slope_def_field, sub_div]
      rw [hcongr, circleIntegral.integral_sub hint_M1 hint_M2, hcauchy_M]
    -- Combine inner and outer identities.
    rw [houter, hinner] at heq_ann
    have hcomb : (∮ ζ in C(0, M), f ζ / (ζ - z)) =
        (2 * ↑π * I) • f z + (∮ ζ in C(0, R), f ζ / (ζ - z)) :=
      eq_add_of_sub_eq' heq_ann
    rw [hcomb, smul_add, inv_smul_smul₀ h2piI]
  -- Show the outer integral tends to `0` as `M → ∞`.
  have hlim_zero :
      Tendsto (fun M : ℝ => (2 * ↑π * I)⁻¹ • (∮ ζ in C(0, M), f ζ / (ζ - z))) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    rw [Metric.tendsto_nhds] at hzero
    obtain ⟨B, hB⟩ := exists_norm_ge_of_eventually_cocompact (hzero (ε / 4) (by linarith))
    refine ⟨max (max B (2 * ‖z‖)) 1, fun M hM => ?_⟩
    have hMB : B ≤ M := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hM
    have hMz : 2 * ‖z‖ ≤ M := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hM
    have hMpos : 0 < M := lt_of_lt_of_le zero_lt_one (le_trans (le_max_right _ _) hM)
    rw [dist_zero_right]
    have hbd : ∀ ζ ∈ sphere (0 : ℂ) M, ‖f ζ / (ζ - z)‖ ≤ ε / (2 * M) := by
      intro ζ hζ
      have hζM : ‖ζ‖ = M := by simpa [mem_sphere, dist_zero_right] using hζ
      have hf_small : ‖f ζ‖ ≤ ε / 4 := by
        have hlt := hB ζ (by linarith)
        rw [dist_zero_right] at hlt
        exact hlt.le
      have hdenom : M / 2 ≤ ‖ζ - z‖ := by
        have htri : ‖ζ‖ - ‖z‖ ≤ ‖ζ - z‖ := norm_sub_norm_le ζ z
        linarith
      have hhalf_pos : 0 < M / 2 := half_pos hMpos
      rw [norm_div]
      calc
        ‖f ζ‖ / ‖ζ - z‖ ≤ (ε / 4) / (M / 2) :=
          div_le_div₀ (by linarith) hf_small hhalf_pos hdenom
        _ = ε / (2 * M) := by field_simp; ring
    have hle :=
      circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const hMpos.le hbd
    have hsimp : M * (ε / (2 * M)) = ε / 2 := by field_simp
    linarith
  -- Compare with the eventually-constant value for `M > ‖z‖`.
  have hlim_const :
      Tendsto (fun M : ℝ => (2 * ↑π * I)⁻¹ • (∮ ζ in C(0, M), f ζ / (ζ - z))) atTop
        (𝓝 (f z + (2 * ↑π * I)⁻¹ • (∮ ζ in C(0, R), f ζ / (ζ - z)))) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop ‖z‖] with M hM
    exact (hann M hM).symm
  have hsum_zero : f z + (2 * ↑π * I)⁻¹ • (∮ ζ in C(0, R), f ζ / (ζ - z)) = 0 :=
    tendsto_nhds_unique hlim_const hlim_zero
  have hneg : f z = -((2 * ↑π * I)⁻¹ • (∮ ζ in C(0, R), f ζ / (ζ - z))) :=
    eq_neg_of_add_eq_zero_left hsum_zero
  rw [hneg, ← smul_neg]
  congr 1
  have hneg_int : -(∮ ζ in C(0, R), f ζ / (ζ - z)) = ∮ ζ in C(0, R), -(f ζ / (ζ - z)) := by
    simpa [smul_eq_mul] using (circleIntegral.integral_const_mul (-1 : ℂ)
      (fun ζ => f ζ / (ζ - z)) 0 R).symm
  rw [hneg_int]
  refine circleIntegral.integral_congr hR.le fun ζ _ => ?_
  rw [← div_neg, neg_sub]

/-- Passing admissibility to a limit via Cauchy's exterior integral formula on `C(0, R)`. -/
private lemma isAdmissible_of_tendsto_circle {K : Set ℂ} {g : ℂ → ℂ} {c : ℂ} {R : ℝ}
    (hR : 0 < R) (hK : K ⊆ ball (0 : ℂ) R)
    (hg_diff : DifferentiableOn ℂ g Kᶜ)
    (hg_bdd : ∀ z ∈ Kᶜ, ‖g z‖ ≤ 1)
    {f : ℕ → ℂ → ℂ} {L : ℕ → Set ℂ} {c_seq : ℕ → ℂ}
    (hL : ∀ k, L k ⊆ ball (0 : ℂ) R)
    (hf : ∀ k, IsAdmissible (L k) (f k) (c_seq k))
    (hc : Tendsto c_seq atTop (𝓝 c))
    (hconv_sphere : TendstoUniformlyOn f g atTop (sphere (0 : ℂ) R))
    (hconv_ext : ∀ z : ℂ, R < ‖z‖ → Tendsto (fun k => f k z) atTop (𝓝 (g z))) :
    IsAdmissible K g c := by
  refine ⟨hg_diff, hg_bdd, ?_⟩
  have hsp_sub_K : sphere (0 : ℂ) R ⊆ Kᶜ := fun ζ hζ hk => by
    have h1 : ‖ζ‖ < R := by simpa [mem_ball, dist_zero_right] using hK hk
    have h2 : ‖ζ‖ = R := by simpa [mem_sphere, dist_zero_right] using hζ
    linarith
  have hsp_sub_L : ∀ k, sphere (0 : ℂ) R ⊆ (L k)ᶜ := fun k ζ hζ hk => by
    have h1 : ‖ζ‖ < R := by simpa [mem_ball, dist_zero_right] using hL k hk
    have h2 : ‖ζ‖ = R := by simpa [mem_sphere, dist_zero_right] using hζ
    linarith
  -- Step 1: Identify `c = (2πi)⁻¹ ∮_{C(0, R)} g(ζ) dζ`.
  have hc_int : c = (2 * ↑π * I)⁻¹ • (∮ ζ in C(0, R), g ζ) := by
    have hfk_cont : ∀ᶠ k in atTop, ContinuousOn (f k) (sphere (0 : ℂ) R) :=
      Eventually.of_forall fun k => ((hf k).diff.mono (hsp_sub_L k)).continuousOn
    have hint_lim : Tendsto (fun k => (2 * ↑π * I)⁻¹ • (∮ ζ in C(0, R), f k ζ)) atTop
        (𝓝 ((2 * ↑π * I)⁻¹ • (∮ ζ in C(0, R), g ζ))) :=
      (hconv_sphere.tendsto_circleIntegral_of_continuousOn hR.le hfk_cont).const_smul _
    have hc_lim : Tendsto (fun k => c_seq k) atTop
        (𝓝 ((2 * ↑π * I)⁻¹ • (∮ ζ in C(0, R), g ζ))) := by
      refine hint_lim.congr fun k => ?_
      exact circleIntegral_eq_two_pi_I_mul_of_tendsto_infty hR (hL k)
        (hf k).diff (hf k).tendsto_infty
    exact tendsto_nhds_unique hc hc_lim
  -- Step 2: Identify `g z = (2πi)⁻¹ ∮_{C(0, R)} g(ζ) / (z - ζ) dζ` for every `‖z‖ > R`.
  have hg_int : ∀ z : ℂ, R < ‖z‖ →
      g z = (2 * ↑π * I)⁻¹ • (∮ ζ in C(0, R), g ζ / (z - ζ)) := by
    intro z hz
    have hpos : 0 < ‖z‖ - R := sub_pos.mpr hz
    have hsub_ne : ∀ ζ ∈ sphere (0 : ℂ) R, z - ζ ≠ 0 := by
      intro ζ hζ h0
      have hζR : ‖ζ‖ = R := by simpa [mem_sphere, dist_zero_right] using hζ
      have : ‖z‖ = ‖ζ‖ := by rw [sub_eq_zero.mp h0]
      linarith
    have hunif_div :
        TendstoUniformlyOn (fun k ζ => f k ζ / (z - ζ)) (fun ζ => g ζ / (z - ζ))
          atTop (sphere (0 : ℂ) R) := by
      rw [Metric.tendstoUniformlyOn_iff] at hconv_sphere ⊢
      intro ε hε
      filter_upwards [hconv_sphere (ε * (‖z‖ - R)) (mul_pos hε hpos)] with k hk ζ hζ
      have hζR : ‖ζ‖ = R := by simpa [mem_sphere, dist_zero_right] using hζ
      have hdenom : ‖z‖ - R ≤ ‖z - ζ‖ := by
        have htri : ‖z‖ - ‖ζ‖ ≤ ‖z - ζ‖ := norm_sub_norm_le z ζ
        linarith
      rw [dist_eq_norm, ← sub_div, norm_div]
      have hnum : ‖g ζ - f k ζ‖ < ε * (‖z‖ - R) := by
        simpa [dist_eq_norm] using hk ζ hζ
      calc
        ‖g ζ - f k ζ‖ / ‖z - ζ‖ ≤ ‖g ζ - f k ζ‖ / (‖z‖ - R) :=
          div_le_div_of_nonneg_left (norm_nonneg _) hpos hdenom
        _ < (ε * (‖z‖ - R)) / (‖z‖ - R) :=
          div_lt_div_of_pos_right hnum hpos
        _ = ε := mul_div_cancel_right₀ ε hpos.ne'
    have hfk_div_cont :
        ∀ᶠ k in atTop, ContinuousOn (fun ζ => f k ζ / (z - ζ)) (sphere (0 : ℂ) R) :=
      Eventually.of_forall fun k =>
        ((hf k).diff.mono (hsp_sub_L k)).continuousOn.div
          (continuousOn_const.sub continuousOn_id) hsub_ne
    have hint_lim :
        Tendsto (fun k => (2 * ↑π * I)⁻¹ • (∮ ζ in C(0, R), f k ζ / (z - ζ))) atTop
          (𝓝 ((2 * ↑π * I)⁻¹ • (∮ ζ in C(0, R), g ζ / (z - ζ)))) :=
      (hunif_div.tendsto_circleIntegral_of_continuousOn hR.le hfk_div_cont).const_smul _
    have hfk_lim : Tendsto (fun k => f k z) atTop
        (𝓝 ((2 * ↑π * I)⁻¹ • (∮ ζ in C(0, R), g ζ / (z - ζ)))) := by
      refine hint_lim.congr fun k => ?_
      exact (cauchy_exterior_integral hR (hL k) (hf k).diff
        (tendsto_zero_of_tendsto_mul_cocompact (hf k).tendsto_infty) hz).symm
    exact tendsto_nhds_unique (hconv_ext z hz) hfk_lim
  -- Step 3: Uniform tail bound `‖z * g z - c‖ ≤ R^2 / (‖z‖ - R)` for `‖z‖ > R`.
  have htail : ∀ z : ℂ, R < ‖z‖ → ‖z * g z - c‖ ≤ R ^ 2 / (‖z‖ - R) := by
    intro z hz
    have hpos : 0 < ‖z‖ - R := sub_pos.mpr hz
    have hsub_ne : ∀ ζ ∈ sphere (0 : ℂ) R, z - ζ ≠ 0 := by
      intro ζ hζ h0
      have hζR : ‖ζ‖ = R := by simpa [mem_sphere, dist_zero_right] using hζ
      have : ‖z‖ = ‖ζ‖ := by rw [sub_eq_zero.mp h0]
      linarith
    have hg_cont : ContinuousOn g (sphere (0 : ℂ) R) :=
      (hg_diff.mono hsp_sub_K).continuousOn
    have hint1 : CircleIntegrable (fun ζ => z * (g ζ / (z - ζ))) 0 R :=
      (continuousOn_const.mul (hg_cont.div (continuousOn_const.sub continuousOn_id) hsub_ne)).circleIntegrable
        hR.le
    have hint2 : CircleIntegrable g 0 R := hg_cont.circleIntegrable hR.le
    have hrew : z * g z - c =
        (2 * ↑π * I)⁻¹ • (∮ ζ in C(0, R), g ζ * (ζ / (z - ζ))) := by
      rw [hg_int z hz, hc_int]
      have hmul : z * ((2 * ↑π * I)⁻¹ • (∮ ζ in C(0, R), g ζ / (z - ζ))) =
          (2 * ↑π * I)⁻¹ • (∮ ζ in C(0, R), z * (g ζ / (z - ζ))) := by
        rw [smul_eq_mul, smul_eq_mul, ← mul_assoc, mul_comm z _, mul_assoc,
          ← circleIntegral.integral_const_mul]
      rw [hmul, ← smul_sub, ← circleIntegral.integral_sub hint1 hint2]
      congr 1
      refine circleIntegral.integral_congr hR.le fun ζ hζ => ?_
      have hne : z - ζ ≠ 0 := hsub_ne ζ hζ
      field_simp [hne]
      ring
    rw [hrew]
    have hbd : ∀ ζ ∈ sphere (0 : ℂ) R, ‖g ζ * (ζ / (z - ζ))‖ ≤ R / (‖z‖ - R) := by
      intro ζ hζ
      have hζR : ‖ζ‖ = R := by simpa [mem_sphere, dist_zero_right] using hζ
      have hdenom : ‖z‖ - R ≤ ‖z - ζ‖ := by
        have htri : ‖z‖ - ‖ζ‖ ≤ ‖z - ζ‖ := norm_sub_norm_le z ζ
        linarith
      have hg1 : ‖g ζ‖ ≤ 1 := hg_bdd ζ (hsp_sub_K hζ)
      rw [norm_mul, norm_div, hζR]
      calc
        ‖g ζ‖ * (R / ‖z - ζ‖) ≤ 1 * (R / ‖z - ζ‖) :=
          mul_le_mul_of_nonneg_right hg1 (div_nonneg hR.le (norm_nonneg _))
        _ = R / ‖z - ζ‖ := one_mul _
        _ ≤ R / (‖z‖ - R) := div_le_div_of_nonneg_left hR.le hpos hdenom
    have hle := circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const hR.le hbd
    have hsq : R * (R / (‖z‖ - R)) = R ^ 2 / (‖z‖ - R) := by ring
    linarith
  -- Step 4: Conclude `z * g z → c` along `cocompact ℂ`.
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [eventually_norm_ge_cocompact (R + R ^ 2 / ε + 1)] with z hz
  have hzR : R < ‖z‖ := by
    have : 0 ≤ R ^ 2 / ε := div_nonneg (sq_nonneg R) hε.le
    linarith
  have hsub_gt : R ^ 2 / ε < ‖z‖ - R := by linarith
  have hsub_pos : 0 < ‖z‖ - R := sub_pos.mpr hzR
  rw [dist_eq_norm]
  calc
    ‖z * g z - c‖ ≤ R ^ 2 / (‖z‖ - R) := htail z hzR
    _ < ε := by
      rw [div_lt_iff₀ hsub_pos]
      have h1 : R ^ 2 < ε * (‖z‖ - R) := by
        have := (div_lt_iff₀ hε).mp hsub_gt
        linarith
      linarith

/-- Multiplying an admissible function by a complex scalar of modulus at most `1` preserves
admissibility. -/
private lemma IsAdmissible.const_mul {K : Set ℂ} {f : ℂ → ℂ} {c u : ℂ}
    (hf : IsAdmissible K f c) (hu : ‖u‖ ≤ 1) :
    IsAdmissible K (fun z => u * f z) (u * c) where
  diff := (differentiableOn_const u).mul hf.diff
  norm_le z hz := by
    rw [norm_mul]
    calc
      ‖u‖ * ‖f z‖ ≤ 1 * 1 := mul_le_mul hu (hf.norm_le z hz) (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  tendsto_infty := by
    have h1 : Tendsto (fun z : ℂ => u * (z * f z)) (cocompact ℂ) (𝓝 (u * c)) :=
      (tendsto_const_nhds (x := u)).mul hf.tendsto_infty
    exact h1.congr fun z => by ring

/-- Rotating an admissible function so that its derivative at infinity is real and nonnegative. -/
private lemma exists_admissible_norm {K : Set ℂ} {f : ℂ → ℂ} {c : ℂ}
    (hf : IsAdmissible K f c) :
    ∃ f' : ℂ → ℂ, IsAdmissible K f' (‖c‖ : ℂ) := by
  by_cases hc : c = 0
  · refine ⟨f, ?_⟩
    simpa [hc] using hf
  · let u : ℂ := (‖c‖ : ℂ) / c
    have hu : ‖u‖ ≤ 1 := by
      simp only [u, norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg c)]
      rw [div_self (norm_ne_zero_iff.mpr hc)]
    have huc : u * c = (‖c‖ : ℂ) := div_mul_cancel₀ (‖c‖ : ℂ) hc
    refine ⟨fun z => u * f z, ?_⟩
    simpa [huc] using hf.const_mul hu

/-- **Existence of an Extremal Ahlfors Function**: for every compact set `K ⊆ ℂ`, there exists an
admissible function `f` on `Kᶜ` attaining `f'(∞) = γ(K)`. -/
theorem exists_ahlfors_function {K : Set ℂ} (hK : IsCompact K) :
    ∃ f : ℂ → ℂ, IsAdmissible K f (analyticCapacity K : ℂ) := by
  -- Construct a maximizing sequence with real nonnegative derivatives at infinity.
  have hmax : ∀ n : ℕ, ∃ (f : ℂ → ℂ) (r : ℝ),
      IsAdmissible K f (r : ℂ) ∧
        analyticCapacity K - 1 / ((n : ℝ) + 1) < r ∧ r ≤ analyticCapacity K := by
    intro n
    have hlt : analyticCapacity K - 1 / ((n : ℝ) + 1) < sSup (admissibleValues K) := by
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      change analyticCapacity K - 1 / ((n : ℝ) + 1) < analyticCapacity K
      linarith
    obtain ⟨x, hx_mem, hx_gt⟩ := exists_lt_of_lt_csSup (admissibleValues_nonempty K) hlt
    rcases hx_mem with ⟨f₀, c₀, hf₀, rfl⟩
    obtain ⟨f', hf'⟩ := exists_admissible_norm hf₀
    exact ⟨f', ‖c₀‖, hf', hx_gt, norm_le_analyticCapacity hK.isBounded hf₀⟩
  choose f r hf_adm hr_gt hr_le using hmax
  -- `r n → γ(K)`.
  have hr_tend : Tendsto r atTop (𝓝 (analyticCapacity K)) := by
    have hlow : Tendsto (fun n : ℕ => analyticCapacity K - 1 / ((n : ℝ) + 1)) atTop
        (𝓝 (analyticCapacity K)) := by
      have hinv : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      simpa using (tendsto_const_nhds (x := analyticCapacity K)).sub hinv
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds
      (fun n => (hr_gt n).le) hr_le
  -- Extract a locally uniformly convergent subsequence on `Kᶜ` via Montel's theorem.
  have hU : IsOpen Kᶜ := hK.isClosed.isOpen_compl
  obtain ⟨φ, g, hφ_mono, hg_diff, hg_bdd, hloc⟩ :=
    montel_bounded_holomorphic hU (M := 1)
      (fun n => (hf_adm n).diff) (fun n z hz => (hf_adm n).norm_le z hz)
  -- Pick `R > 0` with `K ⊆ ball 0 R`.
  obtain ⟨R₀, hR₀⟩ := hK.isBounded.subset_closedBall (0 : ℂ)
  set R : ℝ := max R₀ 0 + 1
  have hR : 0 < R := by linarith [le_max_right R₀ 0]
  have hKR : K ⊆ ball (0 : ℂ) R := fun z hz => by
    have h1 : dist z 0 ≤ R₀ := hR₀ hz
    change dist z 0 < max R₀ 0 + 1
    linarith [le_max_left R₀ 0]
  have hsp_sub : sphere (0 : ℂ) R ⊆ Kᶜ := fun ζ hζ hk => by
    have h1 : ‖ζ‖ < R := by simpa [mem_ball, dist_zero_right] using hKR hk
    have h2 : ‖ζ‖ = R := by simpa [mem_sphere, dist_zero_right] using hζ
    linarith
  have hconv_sphere : TendstoUniformlyOn (fun k => f (φ k)) g atTop (sphere (0 : ℂ) R) :=
    (tendstoLocallyUniformlyOn_iff_forall_isCompact hU).mp hloc (sphere 0 R) hsp_sub
      (isCompact_sphere 0 R)
  have hconv_ext : ∀ z : ℂ, R < ‖z‖ → Tendsto (fun k => f (φ k) z) atTop (𝓝 (g z)) := by
    intro z hz
    have hzK : z ∈ Kᶜ := fun hk => by
      have h1 : ‖z‖ < R := by simpa [mem_ball, dist_zero_right] using hKR hk
      linarith
    exact hloc.tendsto_at hzK
  have hc_tend : Tendsto (fun k => (r (φ k) : ℂ)) atTop (𝓝 (analyticCapacity K : ℂ)) :=
    (Complex.continuous_ofReal.continuousAt.tendsto.comp
      (hr_tend.comp hφ_mono.tendsto_atTop))
  exact ⟨g, isAdmissible_of_tendsto_circle hR hKR hg_diff hg_bdd
    (L := fun _ => K) (fun _ => hKR) (fun k => hf_adm (φ k))
    hc_tend hconv_sphere hconv_ext⟩

/-! ### Part 3: Outer Continuity of Analytic Capacity -/

/-- **Outer Continuity of Analytic Capacity**: for any decreasing sequence of compact sets
`K_0 ⊇ K_1 ⊇ ⋯` in `ℂ`, `γ(K_m) → γ(⋂ m, K_m)` as `m → ∞`. -/
theorem analyticCapacity_outer_continuous {K : ℕ → Set ℂ}
    (hK_comp : ∀ m, IsCompact (K m)) (hK_anti : Antitone K) :
    Tendsto (fun m => analyticCapacity (K m)) atTop (𝓝 (analyticCapacity (⋂ m, K m))) := by
  let K_inf : Set ℂ := ⋂ m, K m
  have hK_inf_comp : IsCompact K_inf :=
    IsCompact.of_isClosed_subset (hK_comp 0)
      (isClosed_iInter fun m => (hK_comp m).isClosed) (iInter_subset K 0)
  let a : ℕ → ℝ := fun m => analyticCapacity (K m)
  have ha_anti : Antitone a := fun m n hmn =>
    analyticCapacity_mono (hK_anti hmn) (hK_comp m).isBounded
  have ha_ge : ∀ m, analyticCapacity K_inf ≤ a m := fun m =>
    analyticCapacity_mono (iInter_subset K m) (hK_comp m).isBounded
  have ha_bdd : BddBelow (Set.range a) := by
    refine ⟨analyticCapacity K_inf, ?_⟩
    rintro _ ⟨m, rfl⟩
    exact ha_ge m
  let L : ℝ := ⨅ m, a m
  have ha_tend : Tendsto a atTop (𝓝 L) := tendsto_atTop_ciInf ha_anti ha_bdd
  have hL_ge : analyticCapacity K_inf ≤ L := le_ciInf ha_ge
  -- It suffices to show `L ≤ analyticCapacity K_inf`.
  suffices hL_le : L ≤ analyticCapacity K_inf by
    have hEq : L = analyticCapacity K_inf := le_antisymm hL_le hL_ge
    rwa [← hEq]
  -- Pick an Ahlfors function `f m` for each `K m`.
  choose f hf_adm using fun m => exists_ahlfors_function (hK_comp m)
  -- Apply eventual Montel on `U := K_infᶜ = ⋃ m, (K m)ᶜ`.
  have hU : IsOpen K_infᶜ := hK_inf_comp.isClosed.isOpen_compl
  have hf_ev : ∀ C ⊆ K_infᶜ, IsCompact C →
      ∃ (V : Set ℂ) (N : ℕ), IsOpen V ∧ C ⊆ V ∧
        (∀ n ≥ N, DifferentiableOn ℂ (f n) V) ∧
        (∀ n ≥ N, ∀ z ∈ V, ‖f n z‖ ≤ 1) := by
    intro C hCU hC
    have hcov : C ⊆ ⋃ m, (K m)ᶜ := by
      simpa [K_inf, compl_iInter] using hCU
    have hdir : Directed (· ⊆ ·) (fun m => (K m)ᶜ) :=
      Monotone.directed_le fun m n hmn => compl_subset_compl.mpr (hK_anti hmn)
    obtain ⟨N, hCN⟩ := hC.elim_directed_cover (fun m => (K m)ᶜ)
      (fun m => (hK_comp m).isClosed.isOpen_compl) hcov hdir
    refine ⟨(K N)ᶜ, N, (hK_comp N).isClosed.isOpen_compl, hCN, ?_, ?_⟩
    · intro n hn
      exact (hf_adm n).diff.mono (compl_subset_compl.mpr (hK_anti hn))
    · intro n hn z hz
      exact (hf_adm n).norm_le z (compl_subset_compl.mpr (hK_anti hn) hz)
  obtain ⟨φ, g, hφ_mono, hg_diff, hg_bdd, hloc⟩ :=
    montel_eventually_bounded_holomorphic hU (M := 1) hf_ev
  -- Pick `R > 0` with `K 0 ⊆ ball 0 R`.
  obtain ⟨R₀, hR₀⟩ := (hK_comp 0).isBounded.subset_closedBall (0 : ℂ)
  set R : ℝ := max R₀ 0 + 1
  have hR : 0 < R := by linarith [le_max_right R₀ 0]
  have hK0R : K 0 ⊆ ball (0 : ℂ) R := fun z hz => by
    have h1 : dist z 0 ≤ R₀ := hR₀ hz
    change dist z 0 < max R₀ 0 + 1
    linarith [le_max_left R₀ 0]
  have hKinfR : K_inf ⊆ ball (0 : ℂ) R := (iInter_subset K 0).trans hK0R
  have hKmR : ∀ m, K m ⊆ ball (0 : ℂ) R := fun m =>
    (hK_anti (Nat.zero_le m)).trans hK0R
  have hsp_sub : sphere (0 : ℂ) R ⊆ K_infᶜ := fun ζ hζ hk => by
    have h1 : ‖ζ‖ < R := by simpa [mem_ball, dist_zero_right] using hKinfR hk
    have h2 : ‖ζ‖ = R := by simpa [mem_sphere, dist_zero_right] using hζ
    linarith
  have hconv_sphere : TendstoUniformlyOn (fun k => f (φ k)) g atTop (sphere (0 : ℂ) R) :=
    (tendstoLocallyUniformlyOn_iff_forall_isCompact hU).mp hloc (sphere 0 R) hsp_sub
      (isCompact_sphere 0 R)
  have hconv_ext : ∀ z : ℂ, R < ‖z‖ → Tendsto (fun k => f (φ k) z) atTop (𝓝 (g z)) := by
    intro z hz
    have hzK : z ∈ K_infᶜ := fun hk => by
      have h1 : ‖z‖ < R := by simpa [mem_ball, dist_zero_right] using hKinfR hk
      linarith
    exact hloc.tendsto_at hzK
  have hc_tend : Tendsto (fun k => (a (φ k) : ℂ)) atTop (𝓝 (L : ℂ)) :=
    Complex.continuous_ofReal.continuousAt.tendsto.comp
      (ha_tend.comp hφ_mono.tendsto_atTop)
  have hg_adm : IsAdmissible K_inf g (L : ℂ) :=
    isAdmissible_of_tendsto_circle hR hKinfR hg_diff hg_bdd
      (L := fun k => K (φ k)) (fun k => hKmR (φ k)) (fun k => hf_adm (φ k))
      hc_tend hconv_sphere hconv_ext
  have hL_nonneg : 0 ≤ L :=
    le_trans (analyticCapacity_nonneg hK_inf_comp.isBounded) hL_ge
  have hnorm_le := norm_le_analyticCapacity hK_inf_comp.isBounded hg_adm
  simpa [Complex.norm_real, Real.norm_of_nonneg hL_nonneg] using hnorm_le

end AnalyticCapacitySubadditivity
