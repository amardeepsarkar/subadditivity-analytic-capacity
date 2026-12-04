import AnalyticCapacitySubadditivity.CircleHarmonicMeasures
import AnalyticCapacitySubadditivity.HardyLaurentRealAnalytic
import AnalyticCapacitySubadditivity.ThetaHessianRealAnalytic
import AnalyticCapacitySubadditivity.SchottkyHarmonicAndFay

/-!
# Real-Analytic Continuation Core for the Static Fay Identity

This module carries out the 1-variable real-analytic continuation argument along the
uniform radial scaling path `t ↦ scaleDiskFamily D t` on `Set.Ioc (0 : ℝ) 1`, reducing the
global `StaticFayIdentity` (on arbitrary circle domains) to proving the Fay identity on
arbitrarily small-radius Schottky circle domains `t ∈ Set.Ioo (0 : ℝ) t₀`.

## Main definitions and results

* `fayDiffScaled`: the full Fay difference function `LHS(t) - RHS(t)` along the scaled disk
  family `scaleDiskFamilyTotal D t`.
* `analyticOnNhd_fayDiffScaled`: `fayDiffScaled` is real-analytic (`AnalyticOnNhd ℝ`) on
  `Set.Ioc (0 : ℝ) 1`.
* `fayDiffScaled_eq_on_Ioc`: on `Set.Ioc (0 : ℝ) 1`, `fayDiffScaled` agrees pointwise with
  the exact Fay difference evaluated at `scaleDiskFamily D t ht`.
* `fayDiffScaled_one_eq` and `fayDiffScaled_one`: vanishing of `fayDiffScaled` at `t = 1`
  yields the exact `StaticFayIdentity` boundary decomposition at `D`.
* `fayDiffScaled_eq_zero_on_Ioc_of_small_Ioo`: 1-variable real-analytic identity principle on
  `Set.Ioc (0 : ℝ) 1` via `AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero`.
* `staticFayIdentity_of_small_radius_fay`: master continuation theorem reducing
  `StaticFayIdentity` to small-radius circle domains `t ∈ Set.Ioo (0 : ℝ) t₀`.
-/

open scoped Topology BigOperators

namespace AnalyticCapacitySubadditivity

/-- The full Fay boundary-decomposition difference `LHS(t) - RHS(t)` along the scaled disk
family `scaleDiskFamilyTotal D t`, using the harmonic-measure period matrix `periodMatrix_hm`,
Abel–Jacobi image `eVec_hm_along_path`, and boundary tangent vector `wVec_hm`. -/
noncomputable def fayDiffScaled {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n))
    (hcard : 2 ≤ A.card) {w : ℂ} (hw : w ∉ D.unionSet A) (j : Fin n) (θ : ℝ)
    (γ : List ℂ) (R : ℝ) (t : ℝ) : ℝ :=
  Kw_hl_scaled D A w hw j θ t -
    (‖Pw_hl_bdry_scaled D A w hw j θ t‖ ^ 2 / Psi_hl_scaled D A w hw t +
      Psi_hl_scaled D A w hw t *
        (deriv (deriv (fun s : ℝ =>
          Real.log (riemannTheta (fun _ => false) (fun _ => false)
            (periodMatrix_hm (scaleDiskFamilyTotal D t) A hcard)
            (fun k => ((eVec_hm_along_path (scaleDiskFamilyTotal D t) A hcard γ R +
              s • wVec_hm (scaleDiskFamilyTotal D t) A hcard j θ) k : ℂ))).re)) 0 -
         deriv (deriv (fun s : ℝ =>
          Real.log (riemannTheta (fun _ => false) (fun _ => false)
            (periodMatrix_hm (scaleDiskFamilyTotal D t) A hcard)
            (fun k => ((0 + s • wVec_hm (scaleDiskFamilyTotal D t) A hcard j θ) k : ℂ))).re)) 0))

/-- The full Fay difference function `fayDiffScaled` is real-analytic (`AnalyticOnNhd ℝ`)
on `Set.Ioc (0 : ℝ) 1`. -/
theorem analyticOnNhd_fayDiffScaled {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n))
    (hcard : 2 ≤ A.card) {w : ℂ} (hw : w ∉ D.unionSet A) {j : Fin n} (hj : j ∈ A)
    (θ : ℝ) {γ : List ℂ} {R : ℝ} (hγ : IsPLChainIn (D.unionSet A)ᶜ w (R : ℂ) γ) :
    AnalyticOnNhd ℝ (fayDiffScaled D A hcard hw j θ γ R) (Set.Ioc (0 : ℝ) 1) := by
  have hKw : AnalyticOnNhd ℝ (Kw_hl_scaled D A w hw j θ) (Set.Ioc (0 : ℝ) 1) :=
    analyticOnNhd_Kw_hl D A hw hj θ
  have hPw_sq : AnalyticOnNhd ℝ (fun t : ℝ => ‖Pw_hl_bdry_scaled D A w hw j θ t‖ ^ 2)
      (Set.Ioc (0 : ℝ) 1) :=
    fun t ht => analyticAt_complex_norm_sq (analyticOnNhd_Pw_hl_bdry D A hw hj θ t ht)
  have hPsi : AnalyticOnNhd ℝ (Psi_hl_scaled D A w hw) (Set.Ioc (0 : ℝ) 1) :=
    analyticOnNhd_Psi_hl D A hw
  have hPsi_ne : ∀ t ∈ Set.Ioc (0 : ℝ) 1, Psi_hl_scaled D A w hw t ≠ 0 := fun t ht =>
    (Psi_hl_scaled_pos D A hw ⟨ht.1, lt_of_le_of_lt ht.2 (maxScaleFactor_gt_one D A hw)⟩).ne'
  have hT_an : ∀ a b : Fin (A.card - 1),
      AnalyticOnNhd ℝ (fun t : ℝ => periodMatrix_hm (scaleDiskFamilyTotal D t) A hcard a b)
        (Set.Ioc (0 : ℝ) 1) :=
    fun a b => periodMatrix_hm_entry_analyticOnNhd_Ioc D A hcard a b
  have hT_pos : ∀ t ∈ Set.Ioc (0 : ℝ) 1,
      (periodMatrix_hm (scaleDiskFamilyTotal D t) A hcard).PosDef :=
    fun t _ => periodMatrix_hm_posDef (scaleDiskFamilyTotal D t) A hcard
  have he_vec_an := eVec_hm_along_path_analyticOnNhd_Ioc D A hcard hγ
  have he_an : ∀ k : Fin (A.card - 1),
      AnalyticOnNhd ℝ (fun t : ℝ => eVec_hm_along_path (scaleDiskFamilyTotal D t) A hcard γ R k)
        (Set.Ioc (0 : ℝ) 1) :=
    fun k t ht =>
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (A.card - 1) => ℝ) k).analyticAt _
        |>.comp (he_vec_an t ht)
  have hw_vec_an := wVec_hm_analyticOnNhd_Ioc D A hcard hj θ
  have hw_an : ∀ k : Fin (A.card - 1),
      AnalyticOnNhd ℝ (fun t : ℝ => wVec_hm (scaleDiskFamilyTotal D t) A hcard j θ k)
        (Set.Ioc (0 : ℝ) 1) :=
    fun k t ht =>
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (A.card - 1) => ℝ) k).analyticAt _
        |>.comp (hw_vec_an t ht)
  have hHess_e : AnalyticOnNhd ℝ (fun t : ℝ =>
      deriv (deriv (fun s : ℝ =>
        Real.log (riemannTheta (fun _ => false) (fun _ => false)
          (periodMatrix_hm (scaleDiskFamilyTotal D t) A hcard)
          (fun k => ((eVec_hm_along_path (scaleDiskFamilyTotal D t) A hcard γ R +
            s • wVec_hm (scaleDiskFamilyTotal D t) A hcard j θ) k : ℂ))).re)) 0)
      (Set.Ioc (0 : ℝ) 1) :=
    analyticOnNhd_theta_log_hessian_entrywise hT_an hT_pos he_an hw_an
  have h0_an : ∀ k : Fin (A.card - 1),
      AnalyticOnNhd ℝ (fun _ : ℝ => (0 : Fin (A.card - 1) → ℝ) k) (Set.Ioc (0 : ℝ) 1) :=
    fun _ => analyticOnNhd_const
  have hHess_0 : AnalyticOnNhd ℝ (fun t : ℝ =>
      deriv (deriv (fun s : ℝ =>
        Real.log (riemannTheta (fun _ => false) (fun _ => false)
          (periodMatrix_hm (scaleDiskFamilyTotal D t) A hcard)
          (fun k => ((0 + s • wVec_hm (scaleDiskFamilyTotal D t) A hcard j θ) k : ℂ))).re)) 0)
      (Set.Ioc (0 : ℝ) 1) :=
    analyticOnNhd_theta_log_hessian_entrywise
      (e_vec := fun _ : ℝ => (0 : Fin (A.card - 1) → ℝ)) hT_an hT_pos h0_an hw_an
  intro t ht
  unfold fayDiffScaled
  exact (hKw t ht).fun_sub
    (((hPw_sq t ht).fun_div (hPsi t ht) (hPsi_ne t ht)).fun_add
      ((hPsi t ht).fun_mul ((hHess_e t ht).fun_sub (hHess_0 t ht))))

/-- For every `t ∈ Set.Ioc (0 : ℝ) 1`, `fayDiffScaled` equals the exact Fay difference
evaluated at `Dt := scaleDiskFamily D t ht`. -/
theorem fayDiffScaled_eq_on_Ioc {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n))
    (hcard : 2 ≤ A.card) {w : ℂ} (hw : w ∉ D.unionSet A) (j : Fin n) (θ : ℝ)
    (γ : List ℂ) (R : ℝ) {t : ℝ} (ht : t ∈ Set.Ioc (0 : ℝ) 1) :
    fayDiffScaled D A hcard hw j θ γ R t =
      Kw_hl (scaleDiskFamily D t ht) A w (scaleDiskFamily_mem_compl D A hw ht) j θ -
        (‖Pw_hl (scaleDiskFamily D t ht) A w (scaleDiskFamily_mem_compl D A hw ht)
            (radialPoint (scaleDiskFamily D t ht) j θ 0)‖ ^ 2 /
            Psi_hl (scaleDiskFamily D t ht) A w +
          Psi_hl (scaleDiskFamily D t ht) A w *
            (deriv (deriv (fun s : ℝ =>
              Real.log (riemannTheta (fun _ => false) (fun _ => false)
                (periodMatrix_hm (scaleDiskFamily D t ht) A hcard)
                (fun k => ((eVec_hm_along_path (scaleDiskFamily D t ht) A hcard γ R +
                  s • wVec_hm (scaleDiskFamily D t ht) A hcard j θ) k : ℂ))).re)) 0 -
             deriv (deriv (fun s : ℝ =>
              Real.log (riemannTheta (fun _ => false) (fun _ => false)
                (periodMatrix_hm (scaleDiskFamily D t ht) A hcard)
                (fun k => ((0 + s • wVec_hm (scaleDiskFamily D t ht) A hcard j θ) k : ℂ))).re)) 0)) := by
  simp only [fayDiffScaled, Kw_hl_scaled_eq D A hw j θ ht, Pw_hl_bdry_scaled_eq D A hw j θ ht,
    Psi_hl_scaled_eq D A hw ht, scaleDiskFamilyTotal_eq_scaleDiskFamily D ht]

/-- Evaluation of `fayDiffScaled` at `t = 1`. -/
theorem fayDiffScaled_one_eq {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n))
    (hcard : 2 ≤ A.card) {w : ℂ} (hw : w ∉ D.unionSet A) (j : Fin n) (θ : ℝ)
    (γ : List ℂ) (R : ℝ) :
    fayDiffScaled D A hcard hw j θ γ R 1 =
      Kw_hl D A w hw j θ -
        (‖Pw_hl D A w hw (radialPoint D j θ 0)‖ ^ 2 / Psi_hl D A w +
          Psi_hl D A w *
            (deriv (deriv (fun s : ℝ =>
              Real.log (riemannTheta (fun _ => false) (fun _ => false)
                (periodMatrix_hm D A hcard)
                (fun k => ((eVec_hm_along_path D A hcard γ R +
                  s • wVec_hm D A hcard j θ) k : ℂ))).re)) 0 -
             deriv (deriv (fun s : ℝ =>
              Real.log (riemannTheta (fun _ => false) (fun _ => false)
                (periodMatrix_hm D A hcard)
                (fun k => ((0 + s • wVec_hm D A hcard j θ) k : ℂ))).re)) 0)) := by
  simp only [fayDiffScaled, Kw_hl_scaled_one D A hw j θ, Pw_hl_bdry_scaled_one D A hw j θ,
    Psi_hl_scaled_one D A hw, scaleDiskFamilyTotal_one D]

/-- At `t = 1`, vanishing of `fayDiffScaled` yields the exact `StaticFayIdentity` equation at `D`
with `g := A.card - 1`, `T := periodMatrix_hm D A hcard`,
`e_vec := eVec_hm_along_path D A hcard γ R`, and `w_vec := wVec_hm D A hcard j θ`. -/
theorem fayDiffScaled_one {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n))
    (hcard : 2 ≤ A.card) {w : ℂ} (hw : w ∉ D.unionSet A) (j : Fin n) (θ : ℝ)
    (γ : List ℂ) (R : ℝ)
    (hzero : fayDiffScaled D A hcard hw j θ γ R 1 = 0) :
    Kw_hl D A w hw j θ =
      ‖Pw_hl D A w hw (radialPoint D j θ 0)‖ ^ 2 / Psi_hl D A w +
        Psi_hl D A w *
          (deriv (deriv (fun s : ℝ =>
            Real.log (riemannTheta (fun _ => false) (fun _ => false)
              (periodMatrix_hm D A hcard)
              (fun k => ((eVec_hm_along_path D A hcard γ R +
                s • wVec_hm D A hcard j θ) k : ℂ))).re)) 0 -
           deriv (deriv (fun s : ℝ =>
            Real.log (riemannTheta (fun _ => false) (fun _ => false)
              (periodMatrix_hm D A hcard)
              (fun k => ((0 + s • wVec_hm D A hcard j θ) k : ℂ))).re)) 0) :=
  sub_eq_zero.mp (by rwa [← fayDiffScaled_one_eq D A hcard hw j θ γ R])

/-- Real-analytic continuation lemma: if `fayDiffScaled` vanishes on `Set.Ioo (0 : ℝ) t₀`
for some `t₀ ∈ Set.Ioc (0 : ℝ) 1`, then it vanishes identically on `Set.Ioc (0 : ℝ) 1`. -/
theorem fayDiffScaled_eq_zero_on_Ioc_of_small_Ioo {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n))
    (hcard : 2 ≤ A.card) {w : ℂ} (hw : w ∉ D.unionSet A) {j : Fin n} (hj : j ∈ A)
    (θ : ℝ) {γ : List ℂ} {R : ℝ} (hγ : IsPLChainIn (D.unionSet A)ᶜ w (R : ℂ) γ)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Ioc (0 : ℝ) 1)
    (hvanish : ∀ t ∈ Set.Ioo (0 : ℝ) t₀, fayDiffScaled D A hcard hw j θ γ R t = 0) :
    Set.EqOn (fayDiffScaled D A hcard hw j θ γ R) 0 (Set.Ioc (0 : ℝ) 1) := by
  have han : AnalyticOnNhd ℝ (fayDiffScaled D A hcard hw j θ γ R) (Set.Ioc (0 : ℝ) 1) :=
    analyticOnNhd_fayDiffScaled D A hcard hw hj θ hγ
  have hhalf_Ioo : t₀ / 2 ∈ Set.Ioo (0 : ℝ) t₀ := ⟨half_pos ht₀.1, half_lt_self ht₀.1⟩
  have hhalf_Ioc : t₀ / 2 ∈ Set.Ioc (0 : ℝ) 1 :=
    ⟨hhalf_Ioo.1, le_trans hhalf_Ioo.2.le ht₀.2⟩
  have hevent : fayDiffScaled D A hcard hw j θ γ R =ᶠ[𝓝 (t₀ / 2)] 0 :=
    Filter.eventuallyEq_iff_exists_mem.mpr
      ⟨Set.Ioo (0 : ℝ) t₀, isOpen_Ioo.mem_nhds hhalf_Ioo, fun t ht => hvanish t ht⟩
  exact han.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_Ioc hhalf_Ioc hevent

/-- **Master Real-Analytic Continuation Theorem**: `StaticFayIdentity` holds on all circle
domains as soon as the Fay boundary decomposition holds on arbitrarily small-radius scaled
circle domains `scaleDiskFamily D t` (`t ∈ Set.Ioo (0 : ℝ) t₀`). -/
theorem staticFayIdentity_of_small_radius_fay
    (hsmall : ∀ {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) (hcard : 2 ≤ A.card)
      (j : Fin n) (_ : j ∈ A) (w : ℂ) (hw : w ∉ D.unionSet A) (θ : ℝ)
      (R : ℝ) (γ : List ℂ) (_ : ∀ i ∈ A, ‖D.center i‖ + D.radius i < R)
      (_ : IsPLChainIn (D.unionSet A)ᶜ w (R : ℂ) γ),
      ∃ (t₀ : ℝ) (_ : 0 < t₀) (ht₀ : t₀ ≤ 1),
        ∀ (t : ℝ) (ht : t ∈ Set.Ioo (0 : ℝ) t₀),
          let htIoc : t ∈ Set.Ioc (0 : ℝ) 1 := ⟨ht.1, (lt_of_lt_of_le ht.2 ht₀).le⟩
          let Dt := scaleDiskFamily D t htIoc
          let hwt := scaleDiskFamily_mem_compl D A hw htIoc
          Kw_hl Dt A w hwt j θ =
            ‖Pw_hl Dt A w hwt (radialPoint Dt j θ 0)‖ ^ 2 / Psi_hl Dt A w +
              Psi_hl Dt A w *
                (deriv (deriv (fun s : ℝ =>
                  Real.log (riemannTheta (fun _ => false) (fun _ => false)
                    (periodMatrix_hm Dt A hcard)
                    (fun k => ((eVec_hm_along_path Dt A hcard γ R +
                      s • wVec_hm Dt A hcard j θ) k : ℂ))).re)) 0 -
                 deriv (deriv (fun s : ℝ =>
                  Real.log (riemannTheta (fun _ => false) (fun _ => false)
                    (periodMatrix_hm Dt A hcard)
                    (fun k => ((0 + s • wVec_hm Dt A hcard j θ) k : ℂ))).re)) 0)) :
    StaticFayIdentity := by
  refine ⟨?_⟩
  intro n D A hcard j hj w hw θ
  let R : ℝ := 1 + ∑ i ∈ A, (‖D.center i‖ + D.radius i)
  have hR : ∀ i ∈ A, ‖D.center i‖ + D.radius i < R := by
    intro i hi
    have hle : ‖D.center i‖ + D.radius i ≤ ∑ k ∈ A, (‖D.center k‖ + D.radius k) :=
      Finset.single_le_sum (fun k _ => add_nonneg (norm_nonneg _) (D.radius_pos k).le) hi
    dsimp only [R]
    linarith
  obtain ⟨γ, hγ⟩ := exists_plPath_in_compl_unionSet D A hw hR
  obtain ⟨t₀, ht₀_pos, ht₀_le, hEq⟩ := hsmall D A hcard j hj w hw θ R γ hR hγ
  have hvanish : ∀ t ∈ Set.Ioo (0 : ℝ) t₀, fayDiffScaled D A hcard hw j θ γ R t = 0 := by
    intro t ht
    have htIoc : t ∈ Set.Ioc (0 : ℝ) 1 := ⟨ht.1, (lt_of_lt_of_le ht.2 ht₀_le).le⟩
    rw [fayDiffScaled_eq_on_Ioc D A hcard hw j θ γ R htIoc, sub_eq_zero]
    exact hEq t ht
  have hEqOn : Set.EqOn (fayDiffScaled D A hcard hw j θ γ R) 0 (Set.Ioc (0 : ℝ) 1) :=
    fayDiffScaled_eq_zero_on_Ioc_of_small_Ioo D A hcard hw hj θ hγ ⟨ht₀_pos, ht₀_le⟩ hvanish
  have h1 : fayDiffScaled D A hcard hw j θ γ R 1 = 0 := hEqOn ⟨zero_lt_one, le_rfl⟩
  exact ⟨A.card - 1, periodMatrix_hm D A hcard, periodMatrix_hm_posDef D A hcard,
    eVec_hm_along_path D A hcard γ R, wVec_hm D A hcard j θ,
    fayDiffScaled_one D A hcard hw j θ γ R h1⟩

/-- Convenience variant of `staticFayIdentity_of_small_radius_fay` that does not require the
threshold `t₀ > 0` to satisfy `t₀ ≤ 1` explicitly and passes `ht : t ∈ Set.Ioc (0 : ℝ) 1`
directly. -/
theorem staticFayIdentity_of_small_radius_fay_Ioc
    (hsmall : ∀ {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) (hcard : 2 ≤ A.card)
      (j : Fin n) (_ : j ∈ A) (w : ℂ) (hw : w ∉ D.unionSet A) (θ : ℝ)
      (R : ℝ) (γ : List ℂ) (_ : ∀ i ∈ A, ‖D.center i‖ + D.radius i < R)
      (_ : IsPLChainIn (D.unionSet A)ᶜ w (R : ℂ) γ),
      ∃ t₀ : ℝ, 0 < t₀ ∧
        ∀ (t : ℝ) (ht : t ∈ Set.Ioc (0 : ℝ) 1), t < t₀ →
          let Dt := scaleDiskFamily D t ht
          let hwt := scaleDiskFamily_mem_compl D A hw ht
          Kw_hl Dt A w hwt j θ =
            ‖Pw_hl Dt A w hwt (radialPoint Dt j θ 0)‖ ^ 2 / Psi_hl Dt A w +
              Psi_hl Dt A w *
                (deriv (deriv (fun s : ℝ =>
                  Real.log (riemannTheta (fun _ => false) (fun _ => false)
                    (periodMatrix_hm Dt A hcard)
                    (fun k => ((eVec_hm_along_path Dt A hcard γ R +
                      s • wVec_hm Dt A hcard j θ) k : ℂ))).re)) 0 -
                 deriv (deriv (fun s : ℝ =>
                  Real.log (riemannTheta (fun _ => false) (fun _ => false)
                    (periodMatrix_hm Dt A hcard)
                    (fun k => ((0 + s • wVec_hm Dt A hcard j θ) k : ℂ))).re)) 0)) :
    StaticFayIdentity := by
  refine staticFayIdentity_of_small_radius_fay ?_
  intro n D A hcard j hj w hw θ R γ hR hγ
  obtain ⟨t₀, ht₀_pos, hEq⟩ := hsmall D A hcard j hj w hw θ R γ hR hγ
  refine ⟨min t₀ 1, lt_min ht₀_pos zero_lt_one, min_le_right t₀ 1, ?_⟩
  intro t ht
  exact hEq t ⟨ht.1, (lt_of_lt_of_le ht.2 (min_le_right t₀ 1)).le⟩
    (lt_of_lt_of_le ht.2 (min_le_left t₀ 1))

end AnalyticCapacitySubadditivity
