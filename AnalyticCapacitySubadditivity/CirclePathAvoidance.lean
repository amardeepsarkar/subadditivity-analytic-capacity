import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Topology.Connected.PathConnected
import AnalyticCapacitySubadditivity.Defs

/-!
# Exterior Circle-Domain Connectedness and Piecewise-Linear Contour Integration

This module provides geometric path-avoidance, connectedness, and piecewise-linear contour
integration helpers for finite families of pairwise disjoint closed disks (`DiskFamily n`):

1. **Piecewise-linear paths (`segPoint`, `PLPathIn`, `plAppend`)** and path avoidance around
   finitely many pairwise disjoint closed disks:
   - `exists_plPath_in_compl`: any two points in `(D.unionSet A)ᶜ` are joined by a
     piecewise-linear path in `(D.unionSet A)ᶜ`.
   - `exists_plPath_to_large_radius`: any point in `(D.unionSet A)ᶜ` is joined to a large
     real point `(R : ℂ)` outside all disks in `A`.
2. **Connectedness of exterior circle domains**:
   - `isPathConnected_diskFamily_compl`, `isConnected_diskFamily_compl`,
     `isPreconnected_diskFamily_compl`.
   - `isPathConnected_scaledDomain`, `isConnected_scaledDomain`,
     `isPreconnected_scaledDomain` (and the `D.radius j / lam` variant
     `isPreconnected_divScaledDomain`, `isConnected_divScaledDomain`).
3. **Piecewise-linear contour integrals (`segIntegral`, `plIntegral`)**:
   - Linearity (`plIntegral_add`, `plIntegral_sub`, `plIntegral_smul`, `plIntegral_const_mul`,
     `plIntegral_neg`, `plIntegral_sum`), concatenation (`plIntegral_append`), and reversal
     (`plIntegral_reverse`).
   - Fundamental Theorem of Calculus (`segIntegral_eq_sub_of_hasDerivAt`,
     `plIntegral_eq_sub_of_hasDerivAt`, `plIntegral_eq_sub_of_differentiableOn`).
   - Holomorphicity and real-analyticity of parameter-dependent contour integrals
     (`hasDerivAt_segIntegral_of_holo`, `differentiableOn_segIntegral_of_holo`,
     `segIntegral_analyticAt_of_holo_ext`, `plIntegral_analyticAt_of_holo_ext`,
     `plIntegral_analyticOnNhd_of_holo_ext`, `plIntegral_analyticOnNhd`).
-/

open Complex Metric Set Filter Topology MeasureTheory
open scoped Real BigOperators

namespace AnalyticCapacitySubadditivity.PathAvoidance

/-!
## Section 1: Segments and Piecewise-Linear Paths
-/

/-- Linear interpolation along the directed segment from `a` to `b` at parameter `s ∈ ℝ`. -/
def segPoint (a b : ℂ) (s : ℝ) : ℂ :=
  a + (s : ℂ) * (b - a)

@[simp]
lemma segPoint_zero (a b : ℂ) : segPoint a b 0 = a := by
  simp [segPoint]

@[simp]
lemma segPoint_one (a b : ℂ) : segPoint a b 1 = b := by
  simp [segPoint]

lemma segPoint_symm (a b : ℂ) (s : ℝ) : segPoint b a s = segPoint a b (1 - s) := by
  simp only [segPoint, Complex.ofReal_sub, Complex.ofReal_one]
  ring

lemma segPoint_sub_seg (a b : ℂ) (s t : ℝ) :
    segPoint a (segPoint a b t) s = segPoint a b (s * t) := by
  simp only [segPoint, Complex.ofReal_mul]
  ring

lemma continuous_segPoint (a b : ℂ) : Continuous (segPoint a b) := by
  unfold segPoint
  fun_prop

lemma hasDerivAt_segPoint (a b : ℂ) (s : ℝ) :
    HasDerivAt (segPoint a b) (b - a) s := by
  unfold segPoint
  have h1 : HasDerivAt (fun x : ℝ => (x : ℂ)) (1 : ℂ) s :=
    Complex.ofRealCLM.hasDerivAt
  have h2 : HasDerivAt (fun x : ℝ => (x : ℂ) * (b - a)) (1 * (b - a)) s :=
    h1.mul_const (b - a)
  simpa using h2.const_add a

lemma norm_segPoint_sub_le (a b c : ℂ) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) {r : ℝ}
    (ha : ‖a - c‖ ≤ r) (hb : ‖b - c‖ ≤ r) :
    ‖segPoint a b s - c‖ ≤ r := by
  have hrew : segPoint a b s - c = ((1 - s : ℝ) : ℂ) * (a - c) + (s : ℂ) * (b - c) := by
    simp only [segPoint, Complex.ofReal_sub, Complex.ofReal_one]
    ring
  rw [hrew]
  calc
    ‖((1 - s : ℝ) : ℂ) * (a - c) + (s : ℂ) * (b - c)‖
      ≤ ‖((1 - s : ℝ) : ℂ) * (a - c)‖ + ‖(s : ℂ) * (b - c)‖ := norm_add_le _ _
    _ = |1 - s| * ‖a - c‖ + |s| * ‖b - c‖ := by
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs]
    _ = (1 - s) * ‖a - c‖ + s * ‖b - c‖ := by
      rw [abs_of_nonneg (sub_nonneg.mpr hs.2), abs_of_nonneg hs.1]
    _ ≤ (1 - s) * r + s * r := by
      nlinarith [hs.1, hs.2]
    _ = r := by ring

lemma dist_segPoint_le (a b c : ℂ) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) {r : ℝ}
    (ha : dist a c ≤ r) (hb : dist b c ≤ r) :
    dist (segPoint a b s) c ≤ r := by
  simpa only [dist_eq_norm] using
    norm_segPoint_sub_le a b c hs (by simpa only [dist_eq_norm] using ha)
      (by simpa only [dist_eq_norm] using hb)

/-- `PLPathIn U pts` asserts that `pts` is a nonempty list of vertices in `ℂ` whose consecutive
line segments all lie inside `U`. -/
def PLPathIn (U : Set ℂ) : List ℂ → Prop
  | [] => False
  | [a] => a ∈ U
  | a :: b :: rest =>
      (∀ s ∈ Set.Icc (0 : ℝ) 1, segPoint a b s ∈ U) ∧ PLPathIn U (b :: rest)

lemma PLPathIn.nonempty {U : Set ℂ} {pts : List ℂ} (h : PLPathIn U pts) : pts ≠ [] := by
  cases pts with
  | nil => exact False.elim h
  | cons _ _ => exact List.cons_ne_nil _ _

lemma PLPathIn.mono {U V : Set ℂ} (hUV : U ⊆ V) {pts : List ℂ} (h : PLPathIn U pts) :
    PLPathIn V pts := by
  induction pts with
  | nil => exact False.elim h
  | cons a rest ih =>
    cases rest with
    | nil => exact hUV h
    | cons b tail => exact ⟨fun s hs => hUV (h.1 s hs), ih h.2⟩

lemma PLPathIn.head_mem {U : Set ℂ} {pts : List ℂ} {a : ℂ} (h : PLPathIn U pts)
    (ha : pts.head? = some a) : a ∈ U := by
  cases pts with
  | nil => exact False.elim h
  | cons x rest =>
    simp only [List.head?_cons, Option.some.injEq] at ha
    subst ha
    cases rest with
    | nil => exact h
    | cons y tail =>
      have h0 := h.1 0 ⟨le_rfl, zero_le_one⟩
      simpa using h0

lemma PLPathIn.mem_of_mem {U : Set ℂ} {pts : List ℂ} (h : PLPathIn U pts)
    {p : ℂ} (hp : p ∈ pts) : p ∈ U := by
  induction pts with
  | nil => exact False.elim h
  | cons a rest ih =>
    cases rest with
    | nil =>
      simp only [List.mem_singleton] at hp
      exact hp ▸ h
    | cons b tail =>
      rcases List.mem_cons.mp hp with rfl | htail
      · have h0 := h.1 0 ⟨le_rfl, zero_le_one⟩
        simpa using h0
      · exact ih h.2 htail

lemma PLPathIn.getLast_mem {U : Set ℂ} {pts : List ℂ} {b : ℂ} (h : PLPathIn U pts)
    (hb : pts.getLast? = some b) : b ∈ U :=
  h.mem_of_mem (List.mem_of_getLast? hb)

/-- Concatenate two piecewise-linear vertex lists sharing an endpoint (`p₁.getLast? = p₂.head?`). -/
def plAppend (p₁ p₂ : List ℂ) : List ℂ :=
  p₁ ++ p₂.tail

lemma plAppend_head? {p₁ p₂ : List ℂ} (h₁ : p₁ ≠ []) :
    (plAppend p₁ p₂).head? = p₁.head? := by
  cases p₁ with
  | nil => exact (h₁ rfl).elim
  | cons a rest => simp [plAppend]

lemma plAppend_getLast? {p₁ p₂ : List ℂ} {q : ℂ}
    (h₁ : p₁.getLast? = some q) (h₂ : p₂.head? = some q) :
    (plAppend p₁ p₂).getLast? = p₂.getLast? := by
  cases p₂ with
  | nil => simp at h₂
  | cons a rest =>
    simp only [List.head?_cons, Option.some.injEq] at h₂
    subst h₂
    cases rest with
    | nil => simp [plAppend, h₁]
    | cons b tail =>
      simp only [plAppend, List.tail_cons]
      rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]
      simp

lemma PLPathIn.append {U : Set ℂ} {p₁ p₂ : List ℂ} {q : ℂ}
    (h₁ : PLPathIn U p₁) (h₂ : PLPathIn U p₂)
    (hq₁ : p₁.getLast? = some q) (hq₂ : p₂.head? = some q) :
    PLPathIn U (plAppend p₁ p₂) := by
  induction p₁ with
  | nil => exact False.elim h₁
  | cons a rest ih =>
    cases rest with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at hq₁
      subst hq₁
      cases p₂ with
      | nil => exact False.elim h₂
      | cons x tail =>
        simp only [List.head?_cons, Option.some.injEq] at hq₂
        subst hq₂
        simpa [plAppend] using h₂
    | cons b tail =>
      have hlast : (b :: tail).getLast? = some q := by
        simpa [List.getLast?_cons_cons] using hq₁
      have hrec : PLPathIn U (plAppend (b :: tail) p₂) := ih h₁.2 hlast
      have hcons : plAppend (a :: b :: tail) p₂ = a :: b :: (tail ++ p₂.tail) := rfl
      rw [hcons]
      exact ⟨h₁.1, by simpa [plAppend] using hrec⟩

lemma PLPathIn.reverse {U : Set ℂ} {pts : List ℂ} (h : PLPathIn U pts) :
    PLPathIn U pts.reverse := by
  induction pts with
  | nil => exact False.elim h
  | cons a rest ih =>
    cases rest with
    | nil => simpa using h
    | cons b tail =>
      have hrev : PLPathIn U (b :: tail).reverse := ih h.2
      have hseg : PLPathIn U [b, a] := by
        refine ⟨fun s hs => ?_, ?_⟩
        · rw [segPoint_symm]
          exact h.1 (1 - s) ⟨sub_nonneg.mpr hs.2, sub_le_self 1 hs.1⟩
        · have h0 := h.1 0 ⟨le_rfl, zero_le_one⟩
          simpa [PLPathIn] using h0
      have hlast : (b :: tail).reverse.getLast? = some b := by
        rw [List.getLast?_reverse]
        simp
      have happ := hrev.append hseg hlast (by simp)
      simpa [plAppend] using happ

/-- Any piecewise-linear path in `U` induces a topological path (`JoinedIn U`) between its
endpoints. -/
lemma PLPathIn.joinedIn {U : Set ℂ} {pts : List ℂ} {a b : ℂ}
    (h : PLPathIn U pts) (ha : pts.head? = some a) (hb : pts.getLast? = some b) :
    JoinedIn U a b := by
  induction pts generalizing a with
  | nil => exact False.elim h
  | cons x rest ih =>
    simp only [List.head?_cons, Option.some.injEq] at ha
    subst ha
    cases rest with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at hb
      subst hb
      exact JoinedIn.refl h
    | cons y tail =>
      have hseg : JoinedIn U x y := by
        refine ⟨⟨⟨fun t : unitInterval => segPoint x y t.1,
          (continuous_segPoint x y).comp continuous_subtype_val⟩,
          by simp, by simp⟩, fun t => h.1 t.1 t.2⟩
      have hlast : (y :: tail).getLast? = some b := by
        simpa [List.getLast?_cons_cons] using hb
      exact hseg.trans (ih h.2 rfl hlast)

/-!
## Section 2: Polygonal Arcs in Annuli and Disk-Avoidance Induction
-/

private lemma norm_exp_ofReal_mul_I_sub_one_le (θ : ℝ) :
    ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖ ≤ |θ| := by
  let g : ℝ → ℂ := fun t => Complex.exp ((t : ℂ) * Complex.I)
  have hderiv : ∀ t : ℝ, HasDerivAt g (Complex.I * Complex.exp ((t : ℂ) * Complex.I)) t := by
    intro t
    have h1 : HasDerivAt (fun x : ℝ => (x : ℂ) * Complex.I) (1 * Complex.I) t :=
      Complex.ofRealCLM.hasDerivAt.mul_const Complex.I
    have h2 := (Complex.hasDerivAt_exp ((t : ℂ) * Complex.I)).scomp t h1
    simpa [g, Function.comp_def, smul_eq_mul, mul_comm] using h2
  have hbound : ∀ t ∈ (Set.univ : Set ℝ),
      ‖Complex.I * Complex.exp ((t : ℂ) * Complex.I)‖ ≤ (1 : ℝ) := by
    intro t _
    rw [norm_mul, Complex.norm_I, Complex.norm_exp_ofReal_mul_I, one_mul]
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t _ => (hderiv t).hasDerivWithinAt) hbound convex_univ (Set.mem_univ (0 : ℝ))
    (Set.mem_univ θ)
  simpa [g, Real.norm_eq_abs] using hmvt

/-- Auxiliary vertex chain `[f k, f (k + 1), ..., f (k + m)]`. -/
private def plChain (f : ℕ → ℂ) : ℕ → ℕ → List ℂ
  | k, 0 => [f k]
  | k, m + 1 => f k :: plChain f (k + 1) m

private lemma plChain_head? (f : ℕ → ℂ) (k m : ℕ) :
    (plChain f k m).head? = some (f k) := by
  cases m <;> rfl

private lemma plChain_getLast? (f : ℕ → ℂ) (k m : ℕ) :
    (plChain f k m).getLast? = some (f (k + m)) := by
  induction m generalizing k with
  | zero => simp [plChain]
  | succ m ih =>
    cases m with
    | zero => simp [plChain]
    | succ m' =>
      simp only [plChain, List.getLast?_cons_cons]
      have hrec := ih (k + 1)
      simp only [plChain] at hrec
      rw [hrec]
      congr 2
      omega

private lemma plPathIn_plChain {U : Set ℂ} {f : ℕ → ℂ} {k m : ℕ}
    (hf0 : f k ∈ U)
    (hseg : ∀ i < m, ∀ s ∈ Set.Icc (0 : ℝ) 1, segPoint (f (k + i)) (f (k + i + 1)) s ∈ U) :
    PLPathIn U (plChain f k m) := by
  induction m generalizing k with
  | zero => exact hf0
  | succ m ih =>
    cases m with
    | zero =>
      refine ⟨?_, ?_⟩
      · simpa using hseg 0 (Nat.zero_lt_succ 0)
      · have h1 := hseg 0 (Nat.zero_lt_succ 0) 1 ⟨zero_le_one, le_rfl⟩
        simpa [PLPathIn] using h1
    | succ m' =>
      have h0 : ∀ s ∈ Set.Icc (0 : ℝ) 1, segPoint (f k) (f (k + 1)) s ∈ U := by
        simpa using hseg 0 (Nat.zero_lt_succ _)
      have h1 : f (k + 1) ∈ U := by
        simpa using h0 1 ⟨zero_le_one, le_rfl⟩
      have htail : PLPathIn U (plChain f (k + 1) (m' + 1)) := by
        refine ih h1 (fun i hi s hs => ?_)
        have h' := hseg (i + 1) (Nat.succ_lt_succ hi) s hs
        have heq1 : k + 1 + i = k + (i + 1) := by omega
        rwa [heq1]
      exact ⟨h0, htail⟩

/-- Any two points on the circle `dist z c = r` (`r > ρ ≥ 0`) can be joined by an inscribed
polygonal arc staying inside the half-open annulus `{z | ρ < dist z c ∧ dist z c ≤ r}`. -/
lemma exists_plPath_in_annulus {c : ℂ} {ρ r : ℝ} (hρ : 0 ≤ ρ) (hρr : ρ < r)
    {q₁ q₂ : ℂ} (hq₁ : dist q₁ c = r) (hq₂ : dist q₂ c = r) :
    ∃ pts : List ℂ,
      pts.head? = some q₁ ∧ pts.getLast? = some q₂ ∧
      PLPathIn {z : ℂ | ρ < dist z c ∧ dist z c ≤ r} pts := by
  have hr_pos : 0 < r := lt_of_le_of_lt hρ hρr
  let θ₁ : ℝ := (q₁ - c).arg
  let θ₂ : ℝ := (q₂ - c).arg
  obtain ⟨n₀, hn₀⟩ := exists_nat_gt (r * |θ₂ - θ₁| / (r - ρ))
  let N : ℕ := n₀ + 1
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hstep : r * |θ₂ - θ₁| / (N : ℝ) < r - ρ := by
    have h1 : r * |θ₂ - θ₁| / (r - ρ) < (N : ℝ) := by
      have : (n₀ : ℝ) < (N : ℝ) := by exact_mod_cast Nat.lt_succ_self n₀
      linarith
    have h2 : r * |θ₂ - θ₁| < (N : ℝ) * (r - ρ) := (div_lt_iff₀ (sub_pos.mpr hρr)).mp h1
    exact (div_lt_iff₀ hN_pos).mpr (by linarith)
  let φ : ℕ → ℝ := fun m => θ₁ + ((m : ℝ) / (N : ℝ)) * (θ₂ - θ₁)
  let v : ℕ → ℂ := fun m => c + (r : ℂ) * Complex.exp ((φ m : ℂ) * Complex.I)
  have hv_dist : ∀ m, dist (v m) c = r := by
    intro m
    rw [dist_eq_norm]
    simp only [v, add_sub_cancel_left, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hr_pos.le, Complex.norm_exp_ofReal_mul_I, mul_one]
  have hv0 : v 0 = q₁ := by
    have hnorm : ‖q₁ - c‖ = r := by simpa [dist_eq_norm] using hq₁
    have hpolar := Complex.norm_mul_exp_arg_mul_I (q₁ - c)
    rw [hnorm] at hpolar
    simp only [v, φ, Nat.cast_zero, zero_div, zero_mul, add_zero, θ₁]
    rw [hpolar, add_sub_cancel]
  have hvN : v N = q₂ := by
    have hnorm : ‖q₂ - c‖ = r := by simpa [dist_eq_norm] using hq₂
    have hpolar := Complex.norm_mul_exp_arg_mul_I (q₂ - c)
    rw [hnorm] at hpolar
    have hφN : φ N = θ₂ := by
      simp only [φ, div_self hN_pos.ne', one_mul]
      ring
    simp only [v, hφN, θ₂]
    rw [hpolar, add_sub_cancel]
  refine ⟨plChain v 0 N, ?_, ?_, ?_⟩
  · rw [plChain_head?, hv0]
  · rw [plChain_getLast?, zero_add, hvN]
  · refine plPathIn_plChain ?_ ?_
    · exact ⟨by rw [hv_dist]; exact hρr, by rw [hv_dist]⟩
    · intro i _ s hs
      simp only [zero_add]
      refine ⟨?_, dist_segPoint_le (v i) (v (i + 1)) c hs (hv_dist i).le (hv_dist (i + 1)).le⟩
      have hdiff_φ : φ (i + 1) - φ i = (θ₂ - θ₁) / (N : ℝ) := by
        simp only [φ, Nat.cast_add, Nat.cast_one]
        ring
      have hchord : ‖v (i + 1) - v i‖ ≤ r * |θ₂ - θ₁| / (N : ℝ) := by
        have hrew : v (i + 1) - v i =
            (r : ℂ) * Complex.exp ((φ i : ℂ) * Complex.I) *
              (Complex.exp ((((θ₂ - θ₁) / (N : ℝ) : ℝ) : ℂ) * Complex.I) - 1) := by
          have hexp : Complex.exp ((φ (i + 1) : ℂ) * Complex.I) =
              Complex.exp ((φ i : ℂ) * Complex.I) *
                Complex.exp ((((θ₂ - θ₁) / (N : ℝ) : ℝ) : ℂ) * Complex.I) := by
            rw [← Complex.exp_add, ← add_mul, ← Complex.ofReal_add]
            congr 2
            exact_mod_cast (by linarith : φ (i + 1) = φ i + (θ₂ - θ₁) / (N : ℝ))
          simp only [v]
          rw [hexp]
          ring
        rw [hrew, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr_pos.le,
          Complex.norm_exp_ofReal_mul_I, mul_one]
        have h1 := norm_exp_ofReal_mul_I_sub_one_le ((θ₂ - θ₁) / (N : ℝ))
        have h2 : |(θ₂ - θ₁) / (N : ℝ)| = |θ₂ - θ₁| / (N : ℝ) := by
          rw [abs_div, abs_of_pos hN_pos]
        rw [h2] at h1
        calc
          r * ‖Complex.exp ((((θ₂ - θ₁) / (N : ℝ) : ℝ) : ℂ) * Complex.I) - 1‖
            ≤ r * (|θ₂ - θ₁| / (N : ℝ)) := mul_le_mul_of_nonneg_left h1 hr_pos.le
          _ = r * |θ₂ - θ₁| / (N : ℝ) := by ring
      have htri : ‖v i - c‖ - ‖(s : ℂ) * (v (i + 1) - v i)‖ ≤
          ‖(v i - c) + (s : ℂ) * (v (i + 1) - v i)‖ := by
        have h := norm_sub_norm_le (v i - c) (-((s : ℂ) * (v (i + 1) - v i)))
        simpa [sub_neg_eq_add] using h
      have hseg_rew : segPoint (v i) (v (i + 1)) s - c =
          (v i - c) + (s : ℂ) * (v (i + 1) - v i) := by
        simp only [segPoint]
        ring
      have hs_norm : ‖(s : ℂ) * (v (i + 1) - v i)‖ ≤ ‖v (i + 1) - v i‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.1]
        exact mul_le_of_le_one_left (norm_nonneg _) hs.2
      have hvi_norm : ‖v i - c‖ = r := by simpa [dist_eq_norm] using hv_dist i
      rw [dist_eq_norm, hseg_rew]
      linarith

/-- Given a piecewise-linear path in `V` starting outside `closedBall c r`, either the entire path
avoids `closedBall c r`, or there is a prefix staying in `V ∩ {z | r ≤ dist z c}` that terminates
on the sphere `dist q c = r`. -/
private lemma plPath_prefix_to_sphere {V : Set ℂ} {c : ℂ} {r : ℝ}
    {pts : List ℂ} (hpath : PLPathIn V pts)
    {a : ℂ} (hhead : pts.head? = some a) (ha : r < dist a c) :
    (PLPathIn (V ∩ (closedBall c r)ᶜ) pts) ∨
    (∃ (q : ℂ) (pre : List ℂ),
      dist q c = r ∧
      pre.head? = some a ∧
      pre.getLast? = some q ∧
      PLPathIn (V ∩ {z : ℂ | r ≤ dist z c}) pre) := by
  induction pts generalizing a with
  | nil => exact False.elim hpath
  | cons x rest ih =>
    simp only [List.head?_cons, Option.some.injEq] at hhead
    subst hhead
    cases rest with
    | nil =>
      left
      exact ⟨hpath, by simpa [mem_closedBall, not_le] using ha⟩
    | cons y tail =>
      by_cases hhit : ∃ s ∈ Set.Icc (0 : ℝ) 1, dist (segPoint x y s) c ≤ r
      · right
        let S : Set ℝ := {s ∈ Set.Icc (0 : ℝ) 1 | dist (segPoint x y s) c ≤ r}
        have hS_ne : S.Nonempty := hhit
        have hS_closed : IsClosed S :=
          isClosed_Icc.inter
            (isClosed_le ((continuous_segPoint x y).dist continuous_const) continuous_const)
        have hS_bdd : BddBelow S := ⟨0, fun s hs => hs.1.1⟩
        let s₀ : ℝ := sInf S
        have hs₀_mem : s₀ ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
        have hs₀_Icc : s₀ ∈ Set.Icc (0 : ℝ) 1 := hs₀_mem.1
        have hs₀_le : dist (segPoint x y s₀) c ≤ r := hs₀_mem.2
        have hs₀_pos : 0 < s₀ := by
          rcases eq_or_lt_of_le hs₀_Icc.1 with h0 | hpos
          · exfalso
            rw [← h0, segPoint_zero] at hs₀_le
            linarith
          · exact hpos
        have hbefore : ∀ s ∈ Set.Ico (0 : ℝ) s₀, r < dist (segPoint x y s) c := by
          intro s hs
          by_contra hle
          push Not at hle
          have hs_mem : s ∈ S := ⟨⟨hs.1, le_trans hs.2.le hs₀_Icc.2⟩, hle⟩
          have : s₀ ≤ s := csInf_le hS_bdd hs_mem
          linarith [hs.2]
        have hs₀_ge : r ≤ dist (segPoint x y s₀) c := by
          let u : ℕ → ℝ := fun n => s₀ * (1 - 1 / ((n : ℝ) + 2))
          have hu_tend : Tendsto u atTop (𝓝 s₀) := by
            have hinv : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) := by
              have hcomp := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
              refine hcomp.congr fun n => ?_
              simp only [Function.comp_def, Nat.cast_add, Nat.cast_one]
              ring_nf
            have h1 : Tendsto (fun n : ℕ => s₀ * (1 - (1 : ℝ) / ((n : ℝ) + 2))) atTop
                (𝓝 (s₀ * (1 - 0))) :=
              tendsto_const_nhds.mul (tendsto_const_nhds.sub hinv)
            simpa [u] using h1
          have hf_cont : Continuous (fun s : ℝ => dist (segPoint x y s) c) :=
            (continuous_segPoint x y).dist continuous_const
          refine ge_of_tendsto (hf_cont.continuousAt.tendsto.comp hu_tend) ?_
          refine Eventually.of_forall fun n => ?_
          have hden : (0 : ℝ) < (n : ℝ) + 2 := by positivity
          have hfrac_pos : (0 : ℝ) < 1 / ((n : ℝ) + 2) := div_pos zero_lt_one hden
          have hfrac_lt : 1 / ((n : ℝ) + 2) < 1 := by
            rw [div_lt_one hden]
            linarith
          have hu_mem : u n ∈ Set.Ico (0 : ℝ) s₀ := by
            refine ⟨mul_nonneg hs₀_pos.le (by linarith), ?_⟩
            nlinarith
          exact (hbefore (u n) hu_mem).le
        have hdist_eq : dist (segPoint x y s₀) c = r := le_antisymm hs₀_le hs₀_ge
        refine ⟨segPoint x y s₀, [x, segPoint x y s₀], hdist_eq, rfl, rfl, ?_⟩
        refine ⟨fun u hu => ?_, ⟨hpath.1 s₀ hs₀_Icc, hdist_eq.ge⟩⟩
        rw [segPoint_sub_seg]
        have hus_Icc : u * s₀ ∈ Set.Icc (0 : ℝ) 1 :=
          ⟨mul_nonneg hu.1 hs₀_Icc.1, by nlinarith [hu.1, hu.2, hs₀_Icc.1, hs₀_Icc.2]⟩
        refine ⟨hpath.1 (u * s₀) hus_Icc, ?_⟩
        rcases eq_or_lt_of_le hu.2 with rfl | hult
        · simpa using hdist_eq.ge
        · have hus_lt : u * s₀ < s₀ := by nlinarith
          exact (hbefore (u * s₀) ⟨hus_Icc.1, hus_lt⟩).le
      · push Not at hhit
        have hy : r < dist y c := by
          simpa using hhit 1 ⟨zero_le_one, le_rfl⟩
        have hseg_out : ∀ s ∈ Set.Icc (0 : ℝ) 1, segPoint x y s ∈ V ∩ (closedBall c r)ᶜ :=
          fun s hs => ⟨hpath.1 s hs, by simpa [mem_closedBall, not_le] using hhit s hs⟩
        have hseg_ge : ∀ s ∈ Set.Icc (0 : ℝ) 1, segPoint x y s ∈ V ∩ {z : ℂ | r ≤ dist z c} :=
          fun s hs => ⟨hpath.1 s hs, (hhit s hs).le⟩
        rcases ih hpath.2 rfl hy with hleft | ⟨q, pre, hq, hpre_head, hpre_last, hpre_path⟩
        · left
          exact ⟨hseg_out, hleft⟩
        · right
          cases pre with
          | nil => exact False.elim hpre_path
          | cons p0 ptail =>
            simp only [List.head?_cons, Option.some.injEq] at hpre_head
            subst p0
            refine ⟨q, x :: y :: ptail, hq, rfl, ?_, ⟨hseg_ge, hpre_path⟩⟩
            simpa [List.getLast?_cons_cons] using hpre_last

/-- **Piecewise-Linear Path Avoidance:** Any two points outside a finite union of pairwise
disjoint closed disks can be joined by a piecewise-linear path staying outside the union. -/
theorem exists_plPath_in_compl {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n))
    {a b : ℂ} (ha : a ∉ D.unionSet A) (hb : b ∉ D.unionSet A) :
    ∃ pts : List ℂ, pts.head? = some a ∧ pts.getLast? = some b ∧ PLPathIn (D.unionSet A)ᶜ pts := by
  classical
  induction A using Finset.induction with
  | empty =>
    refine ⟨[a, b], rfl, rfl, ?_⟩
    simp [PLPathIn, DiskFamily.unionSet_empty]
  | @insert j A' hj ih =>
    have ha_union : a ∉ D.disk j ∧ a ∉ D.unionSet A' := by
      simpa [DiskFamily.unionSet_insert, mem_union, not_or] using ha
    have hb_union : b ∉ D.disk j ∧ b ∉ D.unionSet A' := by
      simpa [DiskFamily.unionSet_insert, mem_union, not_or] using hb
    obtain ⟨pts, hpts_head, hpts_last, hpts_path⟩ := ih ha_union.2 hb_union.2
    let c : ℂ := D.center j
    let ρ : ℝ := D.radius j
    have ha_gt : ρ < dist a c := by
      simpa [DiskFamily.disk, mem_closedBall, not_le, c, ρ] using ha_union.1
    have hb_gt : ρ < dist b c := by
      simpa [DiskFamily.disk, mem_closedBall, not_le, c, ρ] using hb_union.1
    let S : Finset ℝ :=
      insert (dist a c) (insert (dist b c) (A'.image fun i => dist c (D.center i) - D.radius i))
    have hS_ne : S.Nonempty := ⟨dist a c, by simp [S]⟩
    let M : ℝ := S.min' hS_ne
    have hρ_lt_M : ρ < M := by
      rw [Finset.lt_min'_iff]
      intro x hx
      simp only [S, Finset.mem_insert, Finset.mem_image] at hx
      rcases hx with rfl | rfl | ⟨i, hi, rfl⟩
      · exact ha_gt
      · exact hb_gt
      · have hij : j ≠ i := fun h => hj (h ▸ hi)
        have hsep := D.disjoint j i hij
        linarith
    let r : ℝ := (ρ + M) / 2
    have hρ_lt_r : ρ < r := by dsimp only [r]; linarith
    have hr_lt_M : r < M := by dsimp only [r]; linarith
    have hr_lt_a : r < dist a c :=
      lt_of_lt_of_le hr_lt_M (Finset.min'_le S _ (by simp [S]))
    have hr_lt_b : r < dist b c :=
      lt_of_lt_of_le hr_lt_M (Finset.min'_le S _ (by simp [S]))
    have hsub_compl : (D.unionSet A')ᶜ ∩ {z : ℂ | r ≤ dist z c} ⊆ (D.unionSet (insert j A'))ᶜ := by
      intro z hz
      rw [DiskFamily.unionSet_insert, mem_compl_iff, mem_union, not_or]
      refine ⟨?_, hz.1⟩
      simp only [DiskFamily.disk, mem_closedBall, not_le]
      exact lt_of_lt_of_le hρ_lt_r hz.2
    have hsub_compl' : (D.unionSet A')ᶜ ∩ (closedBall c r)ᶜ ⊆ (D.unionSet (insert j A'))ᶜ := by
      intro z hz
      exact hsub_compl ⟨hz.1, (by simpa [mem_closedBall, not_le] using hz.2 : r < dist z c).le⟩
    have hann_sub : {z : ℂ | ρ < dist z c ∧ dist z c ≤ r} ⊆ (D.unionSet (insert j A'))ᶜ := by
      intro z hz
      rw [DiskFamily.unionSet_insert, mem_compl_iff, mem_union, not_or]
      refine ⟨?_, ?_⟩
      · simpa [DiskFamily.disk, mem_closedBall, not_le, c, ρ] using hz.1
      · simp only [DiskFamily.unionSet, DiskFamily.disk, mem_iUnion, mem_closedBall,
          exists_prop, not_exists, not_and, not_le]
        intro i hi
        have hMi : M ≤ dist c (D.center i) - D.radius i :=
          Finset.min'_le S _ (by simp [S]; right; right; exact ⟨i, hi, rfl⟩)
        have htri : dist c (D.center i) ≤ dist c z + dist z (D.center i) := dist_triangle _ _ _
        rw [dist_comm c z] at htri
        linarith [hz.2, hr_lt_M]
    rcases plPath_prefix_to_sphere hpts_path hpts_head hr_lt_a with
      havoid | ⟨q₁, pre₁, hq₁, hpre₁_head, hpre₁_last, hpre₁_path⟩
    · exact ⟨pts, hpts_head, hpts_last, havoid.mono hsub_compl'⟩
    · have hrev_path : PLPathIn (D.unionSet A')ᶜ pts.reverse := hpts_path.reverse
      have hrev_head : pts.reverse.head? = some b := by
        rw [List.head?_reverse, hpts_last]
      rcases plPath_prefix_to_sphere hrev_path hrev_head hr_lt_b with
        havoid₂ | ⟨q₂, pre₂, hq₂, hpre₂_head, hpre₂_last, hpre₂_path⟩
      · have hpts_rev_rev : PLPathIn ((D.unionSet A')ᶜ ∩ (closedBall c r)ᶜ) pts := by
          simpa using havoid₂.reverse
        exact ⟨pts, hpts_head, hpts_last, hpts_rev_rev.mono hsub_compl'⟩
      · obtain ⟨arc, harc_head, harc_last, harc_path⟩ :=
          exists_plPath_in_annulus (D.radius_pos j).le hρ_lt_r hq₁ hq₂
        let suf : List ℂ := pre₂.reverse
        have hsuf_head : suf.head? = some q₂ := by
          simp [suf, List.head?_reverse, hpre₂_last]
        have hsuf_last : suf.getLast? = some b := by
          simp [suf, List.getLast?_reverse, hpre₂_head]
        have hsuf_path : PLPathIn (D.unionSet (insert j A'))ᶜ suf :=
          (hpre₂_path.reverse).mono hsub_compl
        have hpre₁' : PLPathIn (D.unionSet (insert j A'))ᶜ pre₁ :=
          hpre₁_path.mono hsub_compl
        have harc' : PLPathIn (D.unionSet (insert j A'))ᶜ arc :=
          harc_path.mono hann_sub
        let p₁₂ : List ℂ := plAppend pre₁ arc
        have hp₁₂_path : PLPathIn (D.unionSet (insert j A'))ᶜ p₁₂ :=
          hpre₁'.append harc' hpre₁_last harc_head
        have hp₁₂_head : p₁₂.head? = some a := by
          rw [plAppend_head? hpre₁'.nonempty, hpre₁_head]
        have hp₁₂_last : p₁₂.getLast? = some q₂ := by
          rw [plAppend_getLast? hpre₁_last harc_head, harc_last]
        let full : List ℂ := plAppend p₁₂ suf
        refine ⟨full, ?_, ?_, hp₁₂_path.append hsuf_path hp₁₂_last hsuf_head⟩
        · rw [plAppend_head? hp₁₂_path.nonempty, hp₁₂_head]
        · rw [plAppend_getLast? hp₁₂_last hsuf_head, hsuf_last]

/-- Every point outside `D.unionSet A` can be connected by a piecewise-linear path in
`(D.unionSet A)ᶜ` to a real point `(R : ℂ)` strictly outside all disks in `A`. -/
theorem exists_plPath_to_large_radius {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n))
    {w : ℂ} (hw : w ∉ D.unionSet A) :
    ∃ (R : ℝ) (pts : List ℂ),
      (∀ j ∈ A, ‖D.center j‖ + D.radius j < R) ∧
      pts.head? = some w ∧ pts.getLast? = some (R : ℂ) ∧ PLPathIn (D.unionSet A)ᶜ pts := by
  let R : ℝ := 1 + ∑ j ∈ A, (‖D.center j‖ + D.radius j)
  have hR_gt : ∀ j ∈ A, ‖D.center j‖ + D.radius j < R := by
    intro j hj
    have hle : ‖D.center j‖ + D.radius j ≤ ∑ i ∈ A, (‖D.center i‖ + D.radius i) :=
      Finset.single_le_sum (fun i _ => add_nonneg (norm_nonneg _) (D.radius_pos i).le) hj
    linarith
  have hR_pos : 0 < R := by
    have hsum_nonneg : 0 ≤ ∑ j ∈ A, (‖D.center j‖ + D.radius j) :=
      Finset.sum_nonneg fun i _ => add_nonneg (norm_nonneg _) (D.radius_pos i).le
    linarith
  have hR_notMem : (R : ℂ) ∉ D.unionSet A := by
    simp only [DiskFamily.unionSet, DiskFamily.disk, mem_iUnion, mem_closedBall,
      exists_prop, not_exists, not_and, not_le]
    intro j hj
    have htri : ‖(R : ℂ)‖ - ‖D.center j‖ ≤ ‖(R : ℂ) - D.center j‖ := norm_sub_norm_le _ _
    rw [Complex.norm_real, Real.norm_of_nonneg hR_pos.le] at htri
    rw [dist_eq_norm]
    linarith [hR_gt j hj]
  obtain ⟨pts, hhead, hlast, hpath⟩ := exists_plPath_in_compl D A hw hR_notMem
  exact ⟨R, pts, hR_gt, hhead, hlast, hpath⟩

/-!
## Section 3: Connectedness of Exterior Circle Domains
-/

/-- The exterior `(D.unionSet A)ᶜ` is path-connected. -/
theorem isPathConnected_diskFamily_compl {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) :
    IsPathConnected (D.unionSet A)ᶜ := by
  let R : ℝ := 1 + ∑ j ∈ A, (‖D.center j‖ + D.radius j)
  have hR_pos : 0 < R := by
    have : 0 ≤ ∑ j ∈ A, (‖D.center j‖ + D.radius j) :=
      Finset.sum_nonneg fun i _ => add_nonneg (norm_nonneg _) (D.radius_pos i).le
    linarith
  have hR_mem : (R : ℂ) ∈ (D.unionSet A)ᶜ := by
    simp only [mem_compl_iff, DiskFamily.unionSet, DiskFamily.disk, mem_iUnion, mem_closedBall,
      exists_prop, not_exists, not_and, not_le]
    intro j hj
    have hle : ‖D.center j‖ + D.radius j ≤ ∑ i ∈ A, (‖D.center i‖ + D.radius i) :=
      Finset.single_le_sum (fun i _ => add_nonneg (norm_nonneg _) (D.radius_pos i).le) hj
    have htri : ‖(R : ℂ)‖ - ‖D.center j‖ ≤ ‖(R : ℂ) - D.center j‖ := norm_sub_norm_le _ _
    rw [Complex.norm_real, Real.norm_of_nonneg hR_pos.le] at htri
    rw [dist_eq_norm]
    linarith
  refine ⟨(R : ℂ), hR_mem, fun y hy => ?_⟩
  obtain ⟨pts, hhead, hlast, hpath⟩ := exists_plPath_in_compl D A hR_mem hy
  exact hpath.joinedIn hhead hlast

/-- The exterior `(D.unionSet A)ᶜ` is connected. -/
theorem isConnected_diskFamily_compl {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) :
    IsConnected (D.unionSet A)ᶜ :=
  (isPathConnected_diskFamily_compl D A).isConnected

/-- The exterior `(D.unionSet A)ᶜ` is preconnected. -/
theorem isPreconnected_diskFamily_compl {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) :
    IsPreconnected (D.unionSet A)ᶜ :=
  (isConnected_diskFamily_compl D A).isPreconnected

/-- Shrinking all radii of a `DiskFamily` by a factor `lam ∈ (0, 1]` preserves disjointness. -/
def DiskFamily.scale {n : ℕ} (D : DiskFamily n) {lam : ℝ} (hlam : 0 < lam) (hlam1 : lam ≤ 1) :
    DiskFamily n where
  center := D.center
  radius := fun j => lam * D.radius j
  radius_pos := fun j => mul_pos hlam (D.radius_pos j)
  disjoint := fun i j hij => by
    have hsep := D.disjoint i j hij
    have hsum_pos : 0 < D.radius i + D.radius j := add_pos (D.radius_pos i) (D.radius_pos j)
    nlinarith

lemma DiskFamily.scale_compl_eq {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n))
    {lam : ℝ} (hlam : 0 < lam) (hlam1 : lam ≤ 1) :
    ((DiskFamily.scale D hlam hlam1).unionSet A)ᶜ =
      {z : ℂ | ∀ j ∈ A, lam * D.radius j < ‖z - D.center j‖} := by
  ext z
  simp [DiskFamily.scale, DiskFamily.unionSet, DiskFamily.disk, dist_eq_norm]

/-- The enlarged exterior domain `{z | ∀ j ∈ A, lam * r_j < ‖z - c_j‖}` (`0 < lam ≤ 1`) is
path-connected. -/
theorem isPathConnected_scaledDomain {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n))
    {lam : ℝ} (hlam : 0 < lam) (hlam1 : lam ≤ 1) :
    IsPathConnected {z : ℂ | ∀ j ∈ A, lam * D.radius j < ‖z - D.center j‖} := by
  rw [← DiskFamily.scale_compl_eq D A hlam hlam1]
  exact isPathConnected_diskFamily_compl (DiskFamily.scale D hlam hlam1) A

/-- The enlarged exterior domain `{z | ∀ j ∈ A, lam * r_j < ‖z - c_j‖}` (`0 < lam ≤ 1`) is
connected. -/
theorem isConnected_scaledDomain {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n))
    {lam : ℝ} (hlam : 0 < lam) (hlam1 : lam ≤ 1) :
    IsConnected {z : ℂ | ∀ j ∈ A, lam * D.radius j < ‖z - D.center j‖} :=
  (isPathConnected_scaledDomain D A hlam hlam1).isConnected

/-- The enlarged exterior domain `{z | ∀ j ∈ A, lam * r_j < ‖z - c_j‖}` (`0 < lam ≤ 1`) is
preconnected. -/
theorem isPreconnected_scaledDomain {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n))
    {lam : ℝ} (hlam : 0 < lam) (hlam1 : lam ≤ 1) :
    IsPreconnected {z : ℂ | ∀ j ∈ A, lam * D.radius j < ‖z - D.center j‖} :=
  (isConnected_scaledDomain D A hlam hlam1).isPreconnected

/-- Piecewise-linear path avoidance inside the scaled domain `{z | ∀ j ∈ A, lam * r_j < ‖z - c_j‖}`. -/
theorem exists_plPath_in_scaledDomain {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n))
    {lam : ℝ} (hlam : 0 < lam) (hlam1 : lam ≤ 1) {a b : ℂ}
    (ha : ∀ j ∈ A, lam * D.radius j < ‖a - D.center j‖)
    (hb : ∀ j ∈ A, lam * D.radius j < ‖b - D.center j‖) :
    ∃ pts : List ℂ, pts.head? = some a ∧ pts.getLast? = some b ∧
      PLPathIn {z : ℂ | ∀ j ∈ A, lam * D.radius j < ‖z - D.center j‖} pts := by
  have heq := DiskFamily.scale_compl_eq D A hlam hlam1
  rw [← heq]
  have ha' : a ∉ (DiskFamily.scale D hlam hlam1).unionSet A := by
    have : a ∈ ((DiskFamily.scale D hlam hlam1).unionSet A)ᶜ := by rw [heq]; exact ha
    exact this
  have hb' : b ∉ (DiskFamily.scale D hlam hlam1).unionSet A := by
    have : b ∈ ((DiskFamily.scale D hlam hlam1).unionSet A)ᶜ := by rw [heq]; exact hb
    exact this
  exact exists_plPath_in_compl (DiskFamily.scale D hlam hlam1) A ha' hb'

/-- Companion version for `⋂ j ∈ A, {z | D.radius j / lam < dist z (D.center j)}` (`1 ≤ lam`). -/
theorem isConnected_divScaledDomain {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n))
    {lam : ℝ} (hlam : 1 ≤ lam) :
    IsConnected (⋂ j ∈ A, {z : ℂ | D.radius j / lam < dist z (D.center j)}) := by
  have hpos : 0 < lam⁻¹ := inv_pos.mpr (lt_of_lt_of_le zero_lt_one hlam)
  have hle : lam⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hlam
  have heq : (⋂ j ∈ A, {z : ℂ | D.radius j / lam < dist z (D.center j)}) =
      {z : ℂ | ∀ j ∈ A, lam⁻¹ * D.radius j < ‖z - D.center j‖} := by
    ext z
    simp [div_eq_inv_mul, dist_eq_norm]
  rw [heq]
  exact isConnected_scaledDomain D A hpos hle

/-- Companion preconnectedness lemma for `⋂ j ∈ A, {z | D.radius j / lam < dist z (D.center j)}`. -/
theorem isPreconnected_divScaledDomain {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n))
    {lam : ℝ} (hlam : 1 ≤ lam) :
    IsPreconnected (⋂ j ∈ A, {z : ℂ | D.radius j / lam < dist z (D.center j)}) :=
  (isConnected_divScaledDomain D A hlam).isPreconnected

/-!
## Section 4: Segment and Piecewise-Linear Contour Integrals
-/

/-- Contour integral of `f` along the directed straight-line segment from `a` to `b`. -/
noncomputable def segIntegral (f : ℂ → ℂ) (a b : ℂ) : ℂ :=
  ∫ s in (0 : ℝ)..(1 : ℝ), f (segPoint a b s) * (b - a)

/-- Contour integral of `f` along a piecewise-linear path given by its vertex list. -/
noncomputable def plIntegral (f : ℂ → ℂ) : List ℂ → ℂ
  | [] => 0
  | [_] => 0
  | a :: b :: rest => segIntegral f a b + plIntegral f (b :: rest)

@[simp]
lemma segIntegral_self (f : ℂ → ℂ) (a : ℂ) : segIntegral f a a = 0 := by
  simp [segIntegral]

lemma segIntegral_reverse (f : ℂ → ℂ) (a b : ℂ) :
    segIntegral f b a = -segIntegral f a b := by
  unfold segIntegral
  have h1 : (fun s : ℝ => f (segPoint b a s) * (a - b)) =
      fun s : ℝ => -(f (segPoint a b (1 - s)) * (b - a)) := by
    funext s
    rw [segPoint_symm]
    ring
  rw [h1, intervalIntegral.integral_neg,
    intervalIntegral.integral_comp_sub_left (fun s => f (segPoint a b s) * (b - a)) (1 : ℝ)]
  norm_num

lemma segIntegral_smul (c : ℂ) (f : ℂ → ℂ) (a b : ℂ) :
    segIntegral (fun z => c • f z) a b = c • segIntegral f a b := by
  unfold segIntegral
  have h : (fun s : ℝ => (c • f (segPoint a b s)) * (b - a)) =
      fun s : ℝ => c • (f (segPoint a b s) * (b - a)) := by
    funext s
    simp [smul_eq_mul, mul_assoc]
  rw [h, intervalIntegral.integral_smul]

lemma segIntegral_const_mul (c : ℂ) (f : ℂ → ℂ) (a b : ℂ) :
    segIntegral (fun z => c * f z) a b = c * segIntegral f a b := by
  simpa [smul_eq_mul] using segIntegral_smul c f a b

lemma segIntegral_neg (f : ℂ → ℂ) (a b : ℂ) :
    segIntegral (fun z => -f z) a b = -segIntegral f a b := by
  simpa using segIntegral_const_mul (-1) f a b

lemma segIntegral_congr {f g : ℂ → ℂ} {a b : ℂ}
    (h : ∀ s ∈ Set.Icc (0 : ℝ) 1, f (segPoint a b s) = g (segPoint a b s)) :
    segIntegral f a b = segIntegral g a b := by
  unfold segIntegral
  refine intervalIntegral.integral_congr fun s hs => ?_
  rw [Set.uIcc_of_le zero_le_one] at hs
  rw [h s hs]

lemma segIntegral_add {f g : ℂ → ℂ} {a b : ℂ}
    (hf : ContinuousOn (fun s : ℝ => f (segPoint a b s)) (Set.Icc 0 1))
    (hg : ContinuousOn (fun s : ℝ => g (segPoint a b s)) (Set.Icc 0 1)) :
    segIntegral (fun z => f z + g z) a b = segIntegral f a b + segIntegral g a b := by
  unfold segIntegral
  have hrew : (fun s : ℝ => (f (segPoint a b s) + g (segPoint a b s)) * (b - a)) =
      fun s : ℝ => f (segPoint a b s) * (b - a) + g (segPoint a b s) * (b - a) := by
    funext s
    ring
  rw [hrew]
  refine intervalIntegral.integral_add ?_ ?_
  · exact (hf.mul continuousOn_const).intervalIntegrable_of_Icc zero_le_one
  · exact (hg.mul continuousOn_const).intervalIntegrable_of_Icc zero_le_one

lemma plIntegral_smul (c : ℂ) (f : ℂ → ℂ) (pts : List ℂ) :
    plIntegral (fun z => c • f z) pts = c • plIntegral f pts := by
  induction pts with
  | nil => simp [plIntegral]
  | cons a rest ih =>
    cases rest with
    | nil => simp [plIntegral]
    | cons b tail =>
      simp only [plIntegral, segIntegral_smul, ih, smul_add]

lemma plIntegral_const_mul (c : ℂ) (f : ℂ → ℂ) (pts : List ℂ) :
    plIntegral (fun z => c * f z) pts = c * plIntegral f pts := by
  simpa [smul_eq_mul] using plIntegral_smul c f pts

lemma plIntegral_neg (f : ℂ → ℂ) (pts : List ℂ) :
    plIntegral (fun z => -f z) pts = -plIntegral f pts := by
  simpa using plIntegral_const_mul (-1) f pts

lemma plIntegral_append {f : ℂ → ℂ} {p₁ p₂ : List ℂ} {q : ℂ}
    (h₁ : p₁.getLast? = some q) (h₂ : p₂.head? = some q) :
    plIntegral f (plAppend p₁ p₂) = plIntegral f p₁ + plIntegral f p₂ := by
  induction p₁ with
  | nil => simp at h₁
  | cons a rest ih =>
    cases rest with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at h₁
      subst h₁
      cases p₂ with
      | nil => simp at h₂
      | cons x tail =>
        simp only [List.head?_cons, Option.some.injEq] at h₂
        subst h₂
        simp [plAppend, plIntegral]
    | cons b tail =>
      have hlast : (b :: tail).getLast? = some q := by
        simpa [List.getLast?_cons_cons] using h₁
      have hrec := ih hlast
      change plIntegral f (a :: b :: (tail ++ p₂.tail)) =
        (segIntegral f a b + plIntegral f (b :: tail)) + plIntegral f p₂
      simp only [plIntegral]
      change segIntegral f a b + plIntegral f (plAppend (b :: tail) p₂) = _
      rw [hrec]
      ring

lemma plIntegral_reverse (f : ℂ → ℂ) (pts : List ℂ) :
    plIntegral f pts.reverse = -plIntegral f pts := by
  induction pts with
  | nil => simp [plIntegral]
  | cons a rest ih =>
    cases rest with
    | nil => simp [plIntegral]
    | cons b tail =>
      have hlast : (b :: tail).reverse.getLast? = some b := by
        rw [List.getLast?_reverse]
        simp
      have hrew : (a :: b :: tail).reverse = plAppend (b :: tail).reverse [b, a] := by
        simp [plAppend]
      rw [hrew, plIntegral_append hlast (by simp), ih]
      simp only [plIntegral, add_zero]
      rw [segIntegral_reverse]
      ring

lemma plIntegral_congr {U : Set ℂ} {f g : ℂ → ℂ} {pts : List ℂ}
    (hpts : PLPathIn U pts) (hfg : ∀ z ∈ U, f z = g z) :
    plIntegral f pts = plIntegral g pts := by
  induction pts with
  | nil => exact False.elim hpts
  | cons a rest ih =>
    cases rest with
    | nil => simp [plIntegral]
    | cons b tail =>
      simp only [plIntegral]
      rw [segIntegral_congr fun s hs => hfg _ (hpts.1 s hs), ih hpts.2]

lemma plIntegral_add {U : Set ℂ} {f g : ℂ → ℂ} {pts : List ℂ}
    (hpts : PLPathIn U pts) (hf : ContinuousOn f U) (hg : ContinuousOn g U) :
    plIntegral (fun z => f z + g z) pts = plIntegral f pts + plIntegral g pts := by
  induction pts with
  | nil => exact False.elim hpts
  | cons a rest ih =>
    cases rest with
    | nil => simp [plIntegral]
    | cons b tail =>
      have hf_seg : ContinuousOn (fun s : ℝ => f (segPoint a b s)) (Set.Icc 0 1) :=
        hf.comp (continuous_segPoint a b).continuousOn (fun s hs => hpts.1 s hs)
      have hg_seg : ContinuousOn (fun s : ℝ => g (segPoint a b s)) (Set.Icc 0 1) :=
        hg.comp (continuous_segPoint a b).continuousOn (fun s hs => hpts.1 s hs)
      simp only [plIntegral]
      rw [segIntegral_add hf_seg hg_seg, ih hpts.2]
      ring

lemma plIntegral_sub {U : Set ℂ} {f g : ℂ → ℂ} {pts : List ℂ}
    (hpts : PLPathIn U pts) (hf : ContinuousOn f U) (hg : ContinuousOn g U) :
    plIntegral (fun z => f z - g z) pts = plIntegral f pts - plIntegral g pts := by
  have h := plIntegral_add hpts hf (hg.neg)
  have hneg : plIntegral (fun z => -g z) pts = -plIntegral g pts := plIntegral_neg g pts
  simpa [sub_eq_add_neg, Pi.neg_def, hneg] using h

lemma plIntegral_sum {ι : Type*} {U : Set ℂ} {s : Finset ι} {f : ι → ℂ → ℂ} {pts : List ℂ}
    (hpts : PLPathIn U pts) (hf : ∀ i ∈ s, ContinuousOn (f i) U) :
    plIntegral (fun z => ∑ i ∈ s, f i z) pts = ∑ i ∈ s, plIntegral (f i) pts := by
  classical
  induction s using Finset.induction with
  | empty =>
    have hzero : ∀ p : List ℂ, plIntegral (fun _ => (0 : ℂ)) p = 0 := by
      intro p
      induction p with
      | nil => simp [plIntegral]
      | cons x r ihr =>
        cases r with
        | nil => simp [plIntegral]
        | cons y t => simp [plIntegral, segIntegral, ihr]
    simpa using hzero pts
  | @insert i s' hi ih =>
    have hcont_i : ContinuousOn (f i) U := hf i (Finset.mem_insert_self i s')
    have hcont_s' : ContinuousOn (fun z => ∑ j ∈ s', f j z) U :=
      continuousOn_finsetSum s' fun j hj => hf j (Finset.mem_insert_of_mem hj)
    have hfun : (fun z => ∑ j ∈ insert i s', f j z) = fun z => f i z + ∑ j ∈ s', f j z := by
      funext z
      exact Finset.sum_insert hi
    rw [hfun, plIntegral_add hpts hcont_i hcont_s',
      ih (fun j hj => hf j (Finset.mem_insert_of_mem hj)), Finset.sum_insert hi]

/-!
## Section 5: Fundamental Theorem of Calculus along Segments and PL Paths
-/

/-- Fundamental theorem of calculus for `segIntegral`. -/
theorem segIntegral_eq_sub_of_hasDerivAt {F f : ℂ → ℂ} {a b : ℂ}
    (hF : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt F (f (segPoint a b s)) (segPoint a b s))
    (hf : ContinuousOn (fun s : ℝ => f (segPoint a b s)) (Set.Icc 0 1)) :
    segIntegral f a b = F b - F a := by
  unfold segIntegral
  have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ => F (segPoint a b t)) (f (segPoint a b s) * (b - a)) s := by
    intro s hs
    rw [Set.uIcc_of_le zero_le_one] at hs
    have hcomp := (hF s hs).scomp s (hasDerivAt_segPoint a b s)
    simpa [Function.comp_def, smul_eq_mul, mul_comm] using hcomp
  have hint : IntervalIntegrable (fun s : ℝ => f (segPoint a b s) * (b - a)) volume 0 1 :=
    (hf.mul continuousOn_const).intervalIntegrable_of_Icc zero_le_one
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  simpa using hftc

/-- Telescoping fundamental theorem of calculus along a piecewise-linear path. -/
theorem plIntegral_eq_sub_of_hasDerivAt {U : Set ℂ} {F f : ℂ → ℂ} {pts : List ℂ} {a b : ℂ}
    (hpts : PLPathIn U pts) (ha : pts.head? = some a) (hb : pts.getLast? = some b)
    (hF : ∀ z ∈ U, HasDerivAt F (f z) z) (hf : ContinuousOn f U) :
    plIntegral f pts = F b - F a := by
  induction pts generalizing a with
  | nil => exact False.elim hpts
  | cons x rest ih =>
    simp only [List.head?_cons, Option.some.injEq] at ha
    subst ha
    cases rest with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at hb
      subst hb
      simp [plIntegral]
    | cons y tail =>
      have hseg : segIntegral f x y = F y - F x :=
        segIntegral_eq_sub_of_hasDerivAt
          (fun s hs => hF _ (hpts.1 s hs))
          (hf.comp (continuous_segPoint x y).continuousOn (fun s hs => hpts.1 s hs))
      have hlast : (y :: tail).getLast? = some b := by
        simpa [List.getLast?_cons_cons] using hb
      have htail : plIntegral f (y :: tail) = F b - F y := ih hpts.2 rfl hlast
      simp only [plIntegral, hseg, htail]
      ring

/-- Telescoping FTC for a function holomorphic on an open set `U` containing a PL path. -/
theorem plIntegral_eq_sub_of_differentiableOn {U : Set ℂ} (hU : IsOpen U) {F : ℂ → ℂ}
    {pts : List ℂ} {a b : ℂ}
    (hpts : PLPathIn U pts) (ha : pts.head? = some a) (hb : pts.getLast? = some b)
    (hF : DifferentiableOn ℂ F U) :
    plIntegral (deriv F) pts = F b - F a :=
  plIntegral_eq_sub_of_hasDerivAt hpts ha hb
    (fun _ hz => (hF.differentiableAt (hU.mem_nhds hz)).hasDerivAt)
    (hF.deriv hU).continuousOn

/-!
## Section 6: Holomorphicity and Real-Analyticity of Parametric Contour Integrals
-/

/-- Differentiation under the segment contour integral for a family `F τ z` that is jointly
continuous on `ball τ₀ δ ×ˢ U` and holomorphic in `τ ∈ ball τ₀ δ` for each `z ∈ U`. -/
theorem hasDerivAt_segIntegral_of_holo {U : Set ℂ} {a b τ₀ τ₁ : ℂ} {δ : ℝ}
    {F : ℂ → ℂ → ℂ}
    (hseg : ∀ s ∈ Set.Icc (0 : ℝ) 1, segPoint a b s ∈ U)
    (hcont : ContinuousOn (fun p : ℂ × ℂ => F p.1 p.2) (ball τ₀ δ ×ˢ U))
    (hdiff : ∀ z ∈ U, DifferentiableOn ℂ (fun τ => F τ z) (ball τ₀ δ))
    (hτ₁ : τ₁ ∈ ball τ₀ δ) :
    HasDerivAt (fun τ => segIntegral (F τ) a b)
      (segIntegral (fun z => deriv (fun τ => F τ z) τ₁) a b) τ₁ := by
  have hdist_lt : dist τ₁ τ₀ < δ := mem_ball.mp hτ₁
  let r : ℝ := (δ - dist τ₁ τ₀) / 3
  have hr : 0 < r := by
    dsimp [r]
    linarith
  have hcb_sub : closedBall τ₁ (2 * r) ⊆ ball τ₀ δ := by
    intro w hw
    rw [mem_ball]
    have h1 : dist w τ₁ ≤ 2 * r := mem_closedBall.mp hw
    have h2 : dist w τ₀ ≤ dist w τ₁ + dist τ₁ τ₀ := dist_triangle w τ₁ τ₀
    dsimp [r] at h1
    linarith
  have hball_sub : ball τ₁ r ⊆ ball τ₀ δ :=
    (ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith))).trans hcb_sub
  let K : Set ℂ := segPoint a b '' Set.Icc (0 : ℝ) 1
  have hK_compact : IsCompact K := isCompact_Icc.image (continuous_segPoint a b)
  have hK_sub : K ⊆ U := by
    rintro z ⟨s, hs, rfl⟩
    exact hseg s hs
  have hprod_compact : IsCompact (closedBall τ₁ (2 * r) ×ˢ K) :=
    (isCompact_closedBall τ₁ (2 * r)).prod hK_compact
  have hprod_sub : closedBall τ₁ (2 * r) ×ˢ K ⊆ ball τ₀ δ ×ˢ U :=
    Set.prod_mono hcb_sub hK_sub
  obtain ⟨M, hM⟩ := hprod_compact.exists_bound_of_continuousOn (hcont.mono hprod_sub)
  have hF_slice_cont : ∀ τ ∈ ball τ₀ δ,
      ContinuousOn (fun s : ℝ => F τ (segPoint a b s) * (b - a)) (Set.Icc 0 1) := by
    intro τ hτ
    have h1 : ContinuousOn (fun s : ℝ => (τ, segPoint a b s)) (Set.Icc 0 1) :=
      continuousOn_const.prodMk (continuous_segPoint a b).continuousOn
    have hmaps : Set.MapsTo (fun s : ℝ => (τ, segPoint a b s)) (Set.Icc 0 1) (ball τ₀ δ ×ˢ U) :=
      fun s hs => ⟨hτ, hseg s hs⟩
    exact (hcont.comp h1 hmaps).mul continuousOn_const
  have hF_meas : ∀ᶠ τ in 𝓝 τ₁,
      AEStronglyMeasurable (fun s : ℝ => F τ (segPoint a b s) * (b - a))
        (volume.restrict (Set.uIoc 0 1)) := by
    refine Filter.eventually_of_mem (Metric.ball_mem_nhds τ₁ hr) fun τ hτ => ?_
    have hc : ContinuousOn (fun s : ℝ => F τ (segPoint a b s) * (b - a)) (Set.uIoc 0 1) :=
      (hF_slice_cont τ (hball_sub hτ)).mono (by
        rw [Set.uIoc_of_le zero_le_one]
        exact Set.Ioc_subset_Icc_self)
    exact hc.aestronglyMeasurable measurableSet_uIoc
  have hF_int : IntervalIntegrable (fun s : ℝ => F τ₁ (segPoint a b s) * (b - a)) volume 0 1 :=
    (hF_slice_cont τ₁ hτ₁).intervalIntegrable_of_Icc zero_le_one
  have hF'_meas : AEStronglyMeasurable
      (fun s : ℝ => deriv (fun τ => F τ (segPoint a b s)) τ₁ * (b - a))
      (volume.restrict (Set.uIoc 0 1)) := by
    let step : ℕ → ℂ := fun n => ((r / ((n : ℝ) + 1) : ℝ) : ℂ)
    let fn : ℕ → ℝ → ℂ := fun n s =>
      ((step n)⁻¹ * (F (τ₁ + step n) (segPoint a b s) - F τ₁ (segPoint a b s))) * (b - a)
    have hstep_mem : ∀ n : ℕ, τ₁ + step n ∈ ball τ₀ δ := by
      intro n
      apply hcb_sub
      rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left]
      simp only [step, Complex.norm_real]
      have hden : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      have hpos : 0 < r / ((n : ℝ) + 1) := div_pos hr (by positivity)
      rw [Real.norm_of_nonneg hpos.le]
      have hle : r / ((n : ℝ) + 1) ≤ r := div_le_self hr.le hden
      linarith
    have hfn_meas : ∀ n : ℕ,
        AEStronglyMeasurable (fn n) (volume.restrict (Set.uIoc 0 1)) := by
      intro n
      have hc1 : ContinuousOn (fun s : ℝ => F (τ₁ + step n) (segPoint a b s)) (Set.Icc 0 1) :=
        hcont.comp (continuousOn_const.prodMk (continuous_segPoint a b).continuousOn)
          (fun s hs => ⟨hstep_mem n, hseg s hs⟩)
      have hc2 : ContinuousOn (fun s : ℝ => F τ₁ (segPoint a b s)) (Set.Icc 0 1) :=
        hcont.comp (continuousOn_const.prodMk (continuous_segPoint a b).continuousOn)
          (fun s hs => ⟨hτ₁, hseg s hs⟩)
      have hc : ContinuousOn (fn n) (Set.uIoc 0 1) :=
        ((continuousOn_const.mul (hc1.sub hc2)).mul continuousOn_const).mono (by
          rw [Set.uIoc_of_le zero_le_one]
          exact Set.Ioc_subset_Icc_self)
      exact hc.aestronglyMeasurable measurableSet_uIoc
    have hstep_tend : Tendsto step atTop (𝓝[≠] (0 : ℂ)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, Eventually.of_forall fun n => ?_⟩
      · have hr_tend : Tendsto (fun n : ℕ => r / ((n : ℝ) + 1)) atTop (𝓝 0) := by
          simpa [div_eq_mul_inv] using
            (tendsto_const_nhds (x := r)).mul
              (tendsto_one_div_add_atTop_nhds_zero_nat)
        have hcomp := (Complex.continuous_ofReal.tendsto 0).comp hr_tend
        refine hcomp.congr fun n => ?_
        simp [step]
      · simp only [Set.mem_compl_iff, Set.mem_singleton_iff, step, Complex.ofReal_eq_zero]
        exact (div_pos hr (by positivity)).ne'
    have hlim : ∀ᵐ s ∂(volume.restrict (Set.uIoc 0 1)),
        Tendsto (fun n => fn n s) atTop
          (𝓝 (deriv (fun τ => F τ (segPoint a b s)) τ₁ * (b - a))) := by
      refine (ae_restrict_mem measurableSet_uIoc).mono fun s hs => ?_
      rw [Set.uIoc_of_le zero_le_one] at hs
      have hs_Icc : s ∈ Set.Icc (0 : ℝ) 1 := Set.Ioc_subset_Icc_self hs
      have hd : HasDerivAt (fun τ => F τ (segPoint a b s))
          (deriv (fun τ => F τ (segPoint a b s)) τ₁) τ₁ :=
        ((hdiff _ (hseg s hs_Icc)).differentiableAt (isOpen_ball.mem_nhds hτ₁)).hasDerivAt
      have hsl := (hd.tendsto_slope_zero.comp hstep_tend).mul_const (b - a)
      simpa [fn, smul_eq_mul] using hsl
    exact aestronglyMeasurable_of_tendsto_ae atTop hfn_meas hlim
  have h_bound : ∀ᵐ s ∂volume, s ∈ Set.uIoc (0 : ℝ) 1 → ∀ τ ∈ ball τ₁ r,
      ‖deriv (fun w => F w (segPoint a b s)) τ * (b - a)‖ ≤ (M / r) * ‖b - a‖ := by
    refine Eventually.of_forall fun s hs τ hτ => ?_
    rw [Set.uIoc_of_le zero_le_one] at hs
    have hs_Icc : s ∈ Set.Icc (0 : ℝ) 1 := Set.Ioc_subset_Icc_self hs
    have hcb_τ : closedBall τ r ⊆ closedBall τ₁ (2 * r) := by
      intro w hw
      rw [mem_closedBall]
      have h1 : dist w τ ≤ r := mem_closedBall.mp hw
      have h2 : dist τ τ₁ < r := mem_ball.mp hτ
      have h3 : dist w τ₁ ≤ dist w τ + dist τ τ₁ := dist_triangle w τ τ₁
      linarith
    have hdiff_cl : DiffContOnCl ℂ (fun w => F w (segPoint a b s)) (ball τ r) :=
      (hdiff _ (hseg s hs_Icc)).diffContOnCl_ball (hcb_τ.trans hcb_sub)
    have hC : ∀ w ∈ sphere τ r, ‖F w (segPoint a b s)‖ ≤ M := by
      intro w hw
      have hw_mem : (w, segPoint a b s) ∈ closedBall τ₁ (2 * r) ×ˢ K :=
        ⟨hcb_τ (sphere_subset_closedBall hw), ⟨s, hs_Icc, rfl⟩⟩
      exact hM (w, segPoint a b s) hw_mem
    have hcauchy : ‖deriv (fun w => F w (segPoint a b s)) τ‖ ≤ M / r :=
      Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr hdiff_cl hC
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right hcauchy (norm_nonneg _)
  have h_diff : ∀ᵐ s ∂volume, s ∈ Set.uIoc (0 : ℝ) 1 → ∀ τ ∈ ball τ₁ r,
      HasDerivAt (fun w => F w (segPoint a b s) * (b - a))
        (deriv (fun w => F w (segPoint a b s)) τ * (b - a)) τ := by
    refine Eventually.of_forall fun s hs τ hτ => ?_
    rw [Set.uIoc_of_le zero_le_one] at hs
    have hs_Icc : s ∈ Set.Icc (0 : ℝ) 1 := Set.Ioc_subset_Icc_self hs
    exact (((hdiff _ (hseg s hs_Icc)).differentiableAt
      (isOpen_ball.mem_nhds (hball_sub hτ))).hasDerivAt).mul_const (b - a)
  exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds τ₁ hr) hF_meas hF_int hF'_meas h_bound intervalIntegrable_const h_diff).2

/-- A segment contour integral depending holomorphically on a complex parameter `τ ∈ ball τ₀ δ`
is complex-differentiable on `ball τ₀ δ`. -/
theorem differentiableOn_segIntegral_of_holo {U : Set ℂ} {a b τ₀ : ℂ} {δ : ℝ}
    {F : ℂ → ℂ → ℂ}
    (hseg : ∀ s ∈ Set.Icc (0 : ℝ) 1, segPoint a b s ∈ U)
    (hcont : ContinuousOn (fun p : ℂ × ℂ => F p.1 p.2) (ball τ₀ δ ×ˢ U))
    (hdiff : ∀ z ∈ U, DifferentiableOn ℂ (fun τ => F τ z) (ball τ₀ δ)) :
    DifferentiableOn ℂ (fun τ => segIntegral (F τ) a b) (ball τ₀ δ) :=
  fun _ hτ₁ =>
    (hasDerivAt_segIntegral_of_holo hseg hcont hdiff hτ₁).differentiableAt.differentiableWithinAt

/-- Real-analyticity at `t₀` of a segment contour integral admitting a local holomorphic extension
`F_ℂ` on `ball (t₀ : ℂ) δ ×ˢ U`. -/
theorem segIntegral_analyticAt_of_holo_ext {U : Set ℂ} {a b : ℂ} {t₀ δ : ℝ}
    {F : ℝ → ℂ → ℂ} {F_ℂ : ℂ → ℂ → ℂ}
    (hδ : 0 < δ)
    (hseg : ∀ s ∈ Set.Icc (0 : ℝ) 1, segPoint a b s ∈ U)
    (hcont : ContinuousOn (fun p : ℂ × ℂ => F_ℂ p.1 p.2) (ball (t₀ : ℂ) δ ×ˢ U))
    (hdiff : ∀ z ∈ U, DifferentiableOn ℂ (fun τ => F_ℂ τ z) (ball (t₀ : ℂ) δ))
    (heq : ∀ t : ℝ, (t : ℂ) ∈ ball (t₀ : ℂ) δ → ∀ z ∈ U, F t z = F_ℂ (t : ℂ) z) :
    AnalyticAt ℝ (fun t => segIntegral (F t) a b) t₀ := by
  have hdiff_seg : DifferentiableOn ℂ (fun τ => segIntegral (F_ℂ τ) a b) (ball (t₀ : ℂ) δ) :=
    differentiableOn_segIntegral_of_holo hseg hcont hdiff
  have hana_C : AnalyticAt ℂ (fun τ => segIntegral (F_ℂ τ) a b) (t₀ : ℂ) :=
    hdiff_seg.analyticAt (Metric.ball_mem_nhds (t₀ : ℂ) hδ)
  have hana_R : AnalyticAt ℝ (fun t : ℝ => segIntegral (F_ℂ (t : ℂ)) a b) t₀ :=
    (hana_C.restrictScalars (𝕜 := ℝ)).comp (Complex.ofRealCLM.analyticAt t₀)
  refine hana_R.congr ?_
  refine Filter.eventually_of_mem (Metric.ball_mem_nhds t₀ hδ) fun t ht => ?_
  have ht_C : (t : ℂ) ∈ ball (t₀ : ℂ) δ := by
    rw [mem_ball] at ht ⊢
    rw [Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, ← dist_eq_norm]
    exact ht
  exact (segIntegral_congr fun s hs => heq t ht_C _ (hseg s hs)).symm

/-- Differentiation under a piecewise-linear contour integral for a holomorphic family `F τ z`. -/
theorem hasDerivAt_plIntegral_of_holo {U : Set ℂ} {τ₀ τ₁ : ℂ} {δ : ℝ}
    {pts : List ℂ} {F : ℂ → ℂ → ℂ}
    (hpts : PLPathIn U pts)
    (hcont : ContinuousOn (fun p : ℂ × ℂ => F p.1 p.2) (ball τ₀ δ ×ˢ U))
    (hdiff : ∀ z ∈ U, DifferentiableOn ℂ (fun τ => F τ z) (ball τ₀ δ))
    (hτ₁ : τ₁ ∈ ball τ₀ δ) :
    HasDerivAt (fun τ => plIntegral (F τ) pts)
      (plIntegral (fun z => deriv (fun τ => F τ z) τ₁) pts) τ₁ := by
  induction pts with
  | nil => exact False.elim hpts
  | cons a rest ih =>
    cases rest with
    | nil =>
      simp only [plIntegral]
      exact hasDerivAt_const τ₁ (0 : ℂ)
    | cons b tail =>
      simp only [plIntegral]
      exact (hasDerivAt_segIntegral_of_holo hpts.1 hcont hdiff hτ₁).add (ih hpts.2)

/-- A piecewise-linear contour integral depending holomorphically on `τ ∈ ball τ₀ δ` is
complex-differentiable on `ball τ₀ δ`. -/
theorem differentiableOn_plIntegral_of_holo {U : Set ℂ} {τ₀ : ℂ} {δ : ℝ}
    {pts : List ℂ} {F : ℂ → ℂ → ℂ}
    (hpts : PLPathIn U pts)
    (hcont : ContinuousOn (fun p : ℂ × ℂ => F p.1 p.2) (ball τ₀ δ ×ˢ U))
    (hdiff : ∀ z ∈ U, DifferentiableOn ℂ (fun τ => F τ z) (ball τ₀ δ)) :
    DifferentiableOn ℂ (fun τ => plIntegral (F τ) pts) (ball τ₀ δ) := by
  induction pts with
  | nil => exact False.elim hpts
  | cons a rest ih =>
    cases rest with
    | nil =>
      simp only [plIntegral]
      exact differentiableOn_const (0 : ℂ)
    | cons b tail =>
      simp only [plIntegral]
      exact (differentiableOn_segIntegral_of_holo hpts.1 hcont hdiff).add (ih hpts.2)

/-- Real-analyticity at `t₀` of a piecewise-linear contour integral admitting a local holomorphic
extension `F_ℂ` on `ball (t₀ : ℂ) δ ×ˢ U`. -/
theorem plIntegral_analyticAt_of_holo_ext {U : Set ℂ} {t₀ δ : ℝ}
    {pts : List ℂ} {F : ℝ → ℂ → ℂ} {F_ℂ : ℂ → ℂ → ℂ}
    (hδ : 0 < δ)
    (hpts : PLPathIn U pts)
    (hcont : ContinuousOn (fun p : ℂ × ℂ => F_ℂ p.1 p.2) (ball (t₀ : ℂ) δ ×ˢ U))
    (hdiff : ∀ z ∈ U, DifferentiableOn ℂ (fun τ => F_ℂ τ z) (ball (t₀ : ℂ) δ))
    (heq : ∀ t : ℝ, (t : ℂ) ∈ ball (t₀ : ℂ) δ → ∀ z ∈ U, F t z = F_ℂ (t : ℂ) z) :
    AnalyticAt ℝ (fun t => plIntegral (F t) pts) t₀ := by
  induction pts with
  | nil => exact False.elim hpts
  | cons a rest ih =>
    cases rest with
    | nil =>
      simp only [plIntegral]
      exact analyticAt_const (𝕜 := ℝ) (v := (0 : ℂ)) (x := t₀)
    | cons b tail =>
      simp only [plIntegral]
      exact (segIntegral_analyticAt_of_holo_ext hδ hpts.1 hcont hdiff heq).add (ih hpts.2)

/-- Real-analyticity on a set `I : Set ℝ` (`AnalyticOnNhd ℝ`) of a piecewise-linear contour
integral admitting a local holomorphic extension around every `t₀ ∈ I`. -/
theorem plIntegral_analyticOnNhd_of_holo_ext {U : Set ℂ} {I : Set ℝ}
    {pts : List ℂ} {F : ℝ → ℂ → ℂ}
    (hpts : PLPathIn U pts)
    (hloc : ∀ t₀ ∈ I, ∃ (δ : ℝ) (F_ℂ : ℂ → ℂ → ℂ),
      0 < δ ∧
      ContinuousOn (fun p : ℂ × ℂ => F_ℂ p.1 p.2) (ball (t₀ : ℂ) δ ×ˢ U) ∧
      (∀ z ∈ U, DifferentiableOn ℂ (fun τ => F_ℂ τ z) (ball (t₀ : ℂ) δ)) ∧
      (∀ t : ℝ, (t : ℂ) ∈ ball (t₀ : ℂ) δ → ∀ z ∈ U, F t z = F_ℂ (t : ℂ) z)) :
    AnalyticOnNhd ℝ (fun t => plIntegral (F t) pts) I := by
  intro t₀ ht₀
  obtain ⟨δ, F_ℂ, hδ, hcont, hdiff, heq⟩ := hloc t₀ ht₀
  exact plIntegral_analyticAt_of_holo_ext hδ hpts hcont hdiff heq

/-- Convenience alias for `plIntegral_analyticOnNhd_of_holo_ext`. -/
theorem plIntegral_analyticOnNhd {U : Set ℂ} {I : Set ℝ}
    {pts : List ℂ} {F : ℝ → ℂ → ℂ}
    (hpts : PLPathIn U pts)
    (hloc : ∀ t₀ ∈ I, ∃ (δ : ℝ) (F_ℂ : ℂ → ℂ → ℂ),
      0 < δ ∧
      ContinuousOn (fun p : ℂ × ℂ => F_ℂ p.1 p.2) (ball (t₀ : ℂ) δ ×ˢ U) ∧
      (∀ z ∈ U, DifferentiableOn ℂ (fun τ => F_ℂ τ z) (ball (t₀ : ℂ) δ)) ∧
      (∀ t : ℝ, (t : ℂ) ∈ ball (t₀ : ℂ) δ → ∀ z ∈ U, F t z = F_ℂ (t : ℂ) z)) :
    AnalyticOnNhd ℝ (fun t => plIntegral (F t) pts) I :=
  plIntegral_analyticOnNhd_of_holo_ext hpts hloc

end AnalyticCapacitySubadditivity.PathAvoidance
