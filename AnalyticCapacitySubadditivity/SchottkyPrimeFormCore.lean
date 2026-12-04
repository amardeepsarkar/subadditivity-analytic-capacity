import AnalyticCapacitySubadditivity.SchottkyGroupCore
import AnalyticCapacitySubadditivity.ComplexInfiniteProduct
import AnalyticCapacitySubadditivity.SchottkyFayAbstract

/-!
# Convergent Schottky–Klein Prime Form, Cross-Ratio Miracle, and Negative-Trace Sign Pinning

This module constructs the convergent Schottky–Klein prime form `ω(z, w)` (`omega_sk`) and its
infinity-normalized counterpart `ω_∞(z)` (`omega_inf_sk`) from the Schottky group `evalSL2` built
in `SchottkyGroupCore.lean`, using the complex infinite-product engine `ComplexInfiniteProduct.lean`.
-/

open Complex Filter Topology Set Finset Metric
open AnalyticCapacitySubadditivity AnalyticCapacitySubadditivity.Schottky

namespace AnalyticCapacitySubadditivity.SchottkyPrime

/-!
## Section 1: Small-Radius Separation Helpers
-/

/-- Generalization of `Schottky.exists_schottkySeparated_scale` to any target contraction factor
`ρ > 0` satisfying `(2 * g - 1) * √ρ < 1 / 2` where `g = A.card - 1`. -/
theorem exists_schottkySeparated_scale_of_rho {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n))
    (hcard : 2 ≤ A.card) {ρ : ℝ} (hρ_pos : 0 < ρ)
    (hρ_small : (2 * ((A.card - 1 : ℕ) : ℝ) - 1) * Real.sqrt ρ < 1 / 2) :
    ∃ (t₀ : ℝ) (ht₀ : t₀ ∈ Set.Ioc (0 : ℝ) 1),
      ∀ (t : ℝ) (ht : t ∈ Set.Ioo (0 : ℝ) t₀),
        IsSchottkySeparated (Schottky.scaleDiskFamily D t ht.1 (ht.2.le.trans ht₀.2)) A hcard ρ := by
  have hA_ne : A.Nonempty := Finset.card_pos.mp (by omega)
  let R_max : ℝ := A.sup' hA_ne D.radius
  have hR_pos : 0 < R_max := by
    obtain ⟨j₀, hj₀⟩ := hA_ne
    exact lt_of_lt_of_le (D.radius_pos j₀) (Finset.le_sup' D.radius hj₀)
  let P : Finset (Fin n × Fin n) := (A ×ˢ A).filter (fun p => p.1 ≠ p.2)
  have hP_ne : P.Nonempty := by
    let k0 : Fin (A.card - 1) := ⟨0, by omega⟩
    refine ⟨(activeIdx A hcard k0, refIdx A hcard), ?_⟩
    simp only [P, Finset.mem_filter, Finset.mem_product]
    exact ⟨⟨activeIdx_mem A hcard k0, refIdx_mem A hcard⟩, activeIdx_ne_refIdx A hcard k0⟩
  let d_min : ℝ := P.inf' hP_ne (fun p => dist (D.center p.1) (D.center p.2))
  have hd_pos : 0 < d_min := by
    rw [Finset.lt_inf'_iff]
    intro p hp
    simp only [P, Finset.mem_filter, Finset.mem_product] at hp
    have hsep := D.disjoint p.1 p.2 hp.2
    linarith [D.radius_pos p.1, D.radius_pos p.2]
  let ε : ℝ := min (1 / 8) (Real.sqrt ρ / 4)
  have hε_pos : 0 < ε := lt_min (by norm_num) (div_pos (Real.sqrt_pos.mpr hρ_pos) (by norm_num))
  let t₀ : ℝ := min 1 (ε * d_min / R_max)
  have ht₀_mem : t₀ ∈ Set.Ioc (0 : ℝ) 1 :=
    ⟨lt_min one_pos (div_pos (mul_pos hε_pos hd_pos) hR_pos), min_le_left _ _⟩
  refine ⟨t₀, ht₀_mem, fun t ht => ⟨hρ_pos, hρ_small, ?_⟩⟩
  intro i hi j hj l hl hjl
  have hRi : D.radius i ≤ R_max := Finset.le_sup' D.radius hi
  have hp_mem : (j, l) ∈ P := by
    simp only [P, Finset.mem_filter, Finset.mem_product]
    exact ⟨⟨hj, hl⟩, hjl⟩
  have hdjl : d_min ≤ dist (D.center j) (D.center l) :=
    Finset.inf'_le (f := fun p : Fin n × Fin n => dist (D.center p.1) (D.center p.2)) hp_mem
  have ht_le : t ≤ ε * d_min / R_max := ht.2.le.trans (min_le_right _ _)
  calc
    (Schottky.scaleDiskFamily D t ht.1 (ht.2.le.trans ht₀_mem.2)).radius i
        = t * D.radius i := rfl
    _ ≤ (ε * d_min / R_max) * R_max :=
        mul_le_mul ht_le hRi (D.radius_pos i).le
          (div_nonneg (mul_nonneg hε_pos.le hd_pos.le) hR_pos.le)
    _ = ε * d_min := div_mul_cancel₀ _ hR_pos.ne'
    _ ≤ ε * dist (D.center j) (D.center l) := mul_le_mul_of_nonneg_left hdjl hε_pos.le

/-- Explicit small-`ρ` condition ensuring coarse tail bounds `< 1 / 8` for negative-trace sign
pinning. -/
def SignPinningSmall {n : ℕ} (A : Finset (Fin n)) (ρ : ℝ) : Prop :=
  4 * ((A.card - 1 : ℕ) : ℝ) * Real.sqrt ρ +
    32 * ((A.card - 1 : ℕ) : ℝ) * (2 * ((A.card - 1 : ℕ) : ℝ) - 1) * ρ ≤ 1 / 32

/-- For any `DiskFamily n` and `A` (`2 ≤ A.card`), there exist `ρ > 0` satisfying `SignPinningSmall`
and a scaling threshold `t₀ ∈ (0, 1]` such that every `t ∈ (0, t₀)` is `IsSchottkySeparated`
with parameter `ρ`. -/
theorem exists_schottkySeparated_scale_for_sign_pinning {n : ℕ} (D : DiskFamily n)
    (A : Finset (Fin n)) (hcard : 2 ≤ A.card) :
    ∃ (ρ : ℝ), SignPinningSmall A ρ ∧
      ∃ (t₀ : ℝ) (ht₀ : t₀ ∈ Set.Ioc (0 : ℝ) 1),
        ∀ (t : ℝ) (ht : t ∈ Set.Ioo (0 : ℝ) t₀),
          IsSchottkySeparated (Schottky.scaleDiskFamily D t ht.1 (ht.2.le.trans ht₀.2)) A hcard ρ := by
  let g : ℝ := ((A.card - 1 : ℕ) : ℝ)
  have hg1 : (1 : ℝ) ≤ g := by change (1 : ℝ) ≤ ((A.card - 1 : ℕ) : ℝ); exact_mod_cast (show 1 ≤ A.card - 1 by omega)
  have hg_pos : 0 < g := by linarith
  let s : ℝ := 1 / (256 * g ^ 2)
  have hs_pos : 0 < s := by positivity
  let ρ : ℝ := s ^ 2
  have hρ_pos : 0 < ρ := sq_pos_of_pos hs_pos
  have hsqrt : Real.sqrt ρ = s := Real.sqrt_sq hs_pos.le
  have hρ_small : (2 * g - 1) * Real.sqrt ρ < 1 / 2 := by
    rw [hsqrt]
    have hden : 0 < 256 * g ^ 2 := by positivity
    rw [show (2 * g - 1) * (1 / (256 * g ^ 2)) = (2 * g - 1) / (256 * g ^ 2) by ring]
    rw [div_lt_iff₀ hden]
    nlinarith
  have hsign : SignPinningSmall A ρ := by
    unfold SignPinningSmall
    change 4 * g * Real.sqrt ρ + 32 * g * (2 * g - 1) * ρ ≤ 1 / 32
    rw [hsqrt]
    have h1 : 4 * g * s ≤ 1 / 64 := by
      have hden : 0 < 256 * g ^ 2 := by positivity
      rw [show 4 * g * s = (4 * g) / (256 * g ^ 2) by simp [s]; ring]
      rw [div_le_iff₀ hden]
      nlinarith
    have h2 : 32 * g * (2 * g - 1) * ρ ≤ 1 / 64 := by
      have hden : 0 < (256 * g ^ 2) ^ 2 := by positivity
      rw [show 32 * g * (2 * g - 1) * ρ = (32 * g * (2 * g - 1)) / (256 * g ^ 2) ^ 2 by
        simp [ρ, s]; ring]
      rw [div_le_iff₀ hden]
      have hg4 : g ^ 2 ≤ g ^ 4 := by
        have hsq : 1 ≤ g ^ 2 := by nlinarith
        calc
          g ^ 2 = g ^ 2 * 1 := (mul_one _).symm
          _ ≤ g ^ 2 * g ^ 2 := mul_le_mul_of_nonneg_left hsq (sq_nonneg g)
          _ = g ^ 4 := by ring
      nlinarith
    linarith
  obtain ⟨t₀, ht₀, hsep⟩ := exists_schottkySeparated_scale_of_rho D A hcard hρ_pos hρ_small
  exact ⟨ρ, hsign, t₀, ht₀, hsep⟩

/-!
## Section 2: Canonical Half-Group `HalfSWord g`, Bijections, and `actInf`
-/

/-- Injective encoding of `SignedGen g := Fin g × Bool` into `ℕ` for a diamond-free total order. -/
def signedGenCode {g : ℕ} (s : SignedGen g) : ℕ :=
  2 * s.1.1 + if s.2 then 1 else 0

lemma signedGenCode_injective {g : ℕ} : Function.Injective (@signedGenCode g) := by
  rintro ⟨⟨a, ha⟩, ba⟩ ⟨⟨b, hb⟩, bb⟩ h
  simp only [signedGenCode] at h
  cases ba <;> cases bb <;> simp_all <;> omega

/-- Lexicographic comparison key `List ℕ` for a reduced Schottky word. -/
def wordKey {g : ℕ} (w : SWord g) : List ℕ :=
  w.1.map signedGenCode

lemma wordKey_injective {g : ℕ} : Function.Injective (@wordKey g) := fun _ _ h =>
  Subtype.ext (List.map_injective_iff.mpr signedGenCode_injective h)

private lemma invList_cons_append_singleton {g : ℕ} (s t : SignedGen g)
    (mid : List (SignedGen g)) :
    invList (s :: (mid ++ [t])) = t.inv :: (invList mid ++ [s.inv]) := by
  simp [invList, List.map_append, List.reverse_append]

private lemma isReduced_mid_of_cons_append_singleton {g : ℕ} (s t : SignedGen g)
    (mid : List (SignedGen g)) (hred : IsReduced (s :: (mid ++ [t]))) :
    IsReduced mid := by
  have h1 : IsReduced (mid ++ [t]) := isReduced_tail hred
  clear hred
  induction mid with
  | nil => trivial
  | cons a rest ih =>
    cases rest with
    | nil => trivial
    | cons b bs =>
      exact ⟨h1.1, ih h1.2⟩

private lemma invList_ne_self_of_isReduced {g : ℕ} :
    ∀ (m : ℕ) (l : List (SignedGen g)), l.length ≤ m → IsReduced l → l ≠ [] → invList l ≠ l := by
  intro m
  induction m with
  | zero =>
    intro l hlen _ hne
    exfalso
    exact hne (List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hlen))
  | succ m ih =>
    intro l hlen hred hne heq
    cases l with
    | nil => exact hne rfl
    | cons s rest =>
      rcases List.eq_nil_or_concat rest with rfl | ⟨mid, t, rfl⟩
      · simp only [invList, List.map_cons, List.map_nil, List.reverse_cons, List.reverse_nil,
          List.nil_append, List.cons.injEq, and_true] at heq
        exact SignedGen.inv_ne_self s heq
      · rw [List.concat_eq_append] at heq hred hlen
        rw [invList_cons_append_singleton] at heq
        have hhead : t.inv = s := (List.cons.inj heq).1
        have htail : invList mid ++ [s.inv] = mid ++ [t] := (List.cons.inj heq).2
        have hmid_eq : invList mid = mid := List.append_inj_left' htail (by simp)
        cases mid with
        | nil =>
          simp only [List.nil_append] at hred
          have hts : t = s.inv := by
            have := congrArg SignedGen.inv hhead
            simpa [SignedGen.inv_inv] using this
          exact hred.1 (by rw [hts, SignedGen.inv_inv])
        | cons a bs =>
          have hmid_len : (a :: bs).length ≤ m := by
            simp only [List.length_cons, List.length_append] at hlen ⊢
            omega
          exact ih (a :: bs) hmid_len (isReduced_mid_of_cons_append_singleton s t (a :: bs) hred)
            (List.cons_ne_nil a bs) hmid_eq

/-- Torsion-freeness of the free Schottky group `SWord g`: no non-identity word equals its
own inverse. -/
theorem halfSWord_ne_inv {g : ℕ} {γ : SWord g} (hγ : γ ≠ 1) : γ ≠ γ⁻¹ := by
  intro heq
  have hnil : γ.1 ≠ [] := fun h => hγ ((SWord.eq_one_iff_val_nil γ).mpr h)
  have hval : invList γ.1 = γ.1 := by
    have := congrArg Subtype.val heq.symm
    simpa [SWord.inv_val] using this
  exact invList_ne_self_of_isReduced γ.1.length γ.1 le_rfl γ.2 hnil hval

/-- Canonical half-group `HalfSWord g` selecting exactly one representative from each inverse
pair `{γ, γ⁻¹}` (`γ ≠ 1`). -/
abbrev HalfSWord (g : ℕ) :=
  { γ : SWord g // γ ≠ 1 ∧ wordKey γ < wordKey γ⁻¹ }

/-- Canonical representative in `HalfSWord g` of any non-identity word `γ ≠ 1`. -/
def halfRep {g : ℕ} {γ : SWord g} (hγ : γ ≠ 1) : HalfSWord g :=
  if h : wordKey γ < wordKey γ⁻¹ then
    ⟨γ, hγ, h⟩
  else
    ⟨γ⁻¹, inv_ne_one.mpr hγ, by
      rw [inv_inv]
      have hne : wordKey γ ≠ wordKey γ⁻¹ := fun heq =>
        halfSWord_ne_inv hγ (wordKey_injective heq)
      exact (lt_or_gt_of_ne hne).resolve_left h⟩

lemma halfRep_val_eq_or_inv {g : ℕ} {γ : SWord g} (hγ : γ ≠ 1) :
    (halfRep hγ).1 = γ ∨ (halfRep hγ).1 = γ⁻¹ := by
  unfold halfRep
  by_cases h : wordKey γ < wordKey γ⁻¹
  · left; simp [h]
  · right; simp [h]

lemma halfRep_of_mem {g : ℕ} (x : HalfSWord g) : halfRep x.2.1 = x := by
  apply Subtype.ext
  simp [halfRep, x.2.2]

lemma halfRep_inv_of_mem {g : ℕ} (x : HalfSWord g) :
    halfRep (inv_ne_one.mpr x.2.1) = x := by
  apply Subtype.ext
  simp [halfRep, lt_asymm x.2.2]

/-- Exact bijection decomposing `{γ : SWord g // γ ≠ 1}` into `HalfSWord g ⊕ HalfSWord g`
via `γ` and `γ⁻¹`. -/
def nonOneSWordEquivHalf (g : ℕ) :
    { γ : SWord g // γ ≠ 1 } ≃ HalfSWord g ⊕ HalfSWord g where
  toFun x :=
    if h : wordKey x.1 < wordKey x.1⁻¹ then
      Sum.inl ⟨x.1, x.2, h⟩
    else
      Sum.inr ⟨x.1⁻¹, inv_ne_one.mpr x.2, by
        rw [inv_inv]
        have hne : wordKey x.1 ≠ wordKey x.1⁻¹ := fun heq =>
          halfSWord_ne_inv x.2 (wordKey_injective heq)
        exact (lt_or_gt_of_ne hne).resolve_left h⟩
  invFun
    | Sum.inl y => ⟨y.1, y.2.1⟩
    | Sum.inr y => ⟨y.1⁻¹, inv_ne_one.mpr y.2.1⟩
  left_inv x := by
    dsimp only
    split_ifs <;> apply Subtype.ext <;> simp
  right_inv y := by
    cases y with
    | inl y =>
      simp [y.2.2]
    | inr y =>
      simp [lt_asymm y.2.2]

lemma nonOneSWordEquivHalf_symm_inl {g : ℕ} (y : HalfSWord g) :
    ((nonOneSWordEquivHalf g).symm (Sum.inl y)).1 = y.1 := rfl

lemma nonOneSWordEquivHalf_symm_inr {g : ℕ} (y : HalfSWord g) :
    ((nonOneSWordEquivHalf g).symm (Sum.inr y)).1 = y.1⁻¹ := rfl

private lemma conj_ne_one {g : ℕ} (η : SWord g) {γ : SWord g} (hγ : γ ≠ 1) :
    η⁻¹ * γ * η ≠ 1 := by
  intro h
  apply hγ
  have h1 : η * (η⁻¹ * γ * η) * η⁻¹ = η * 1 * η⁻¹ := by rw [h]
  simpa [mul_assoc] using h1

private lemma halfRep_eq_of_eq {g : ℕ} {a b : SWord g} (ha : a ≠ 1) (hb : b ≠ 1) (hab : a = b) :
    halfRep ha = halfRep hb := by
  subst hab; rfl

/-- Conjugation bijection on `HalfSWord g` sending `γ` to the canonical representative of
`{η⁻¹ * γ * η, (η⁻¹ * γ * η)⁻¹}`. -/
def halfSWord_conj_equiv {g : ℕ} (η : SWord g) : HalfSWord g ≃ HalfSWord g where
  toFun x := halfRep (conj_ne_one η x.2.1)
  invFun y := halfRep (conj_ne_one η⁻¹ y.2.1)
  left_inv x := by
    dsimp only
    rcases halfRep_val_eq_or_inv (conj_ne_one η x.2.1) with h | h
    · have hEq : (η⁻¹)⁻¹ * (halfRep (conj_ne_one η x.2.1)).1 * η⁻¹ = x.1 := by
        rw [h]; group
      exact (halfRep_eq_of_eq _ x.2.1 hEq).trans (halfRep_of_mem x)
    · have hEq : (η⁻¹)⁻¹ * (halfRep (conj_ne_one η x.2.1)).1 * η⁻¹ = x.1⁻¹ := by
        rw [h]; group
      exact (halfRep_eq_of_eq _ (inv_ne_one.mpr x.2.1) hEq).trans (halfRep_inv_of_mem x)
  right_inv y := by
    dsimp only
    rcases halfRep_val_eq_or_inv (conj_ne_one η⁻¹ y.2.1) with h | h
    · have hEq : η⁻¹ * (halfRep (conj_ne_one η⁻¹ y.2.1)).1 * η = y.1 := by
        rw [h]; group
      exact (halfRep_eq_of_eq _ y.2.1 hEq).trans (halfRep_of_mem y)
    · have hEq : η⁻¹ * (halfRep (conj_ne_one η⁻¹ y.2.1)).1 * η = y.1⁻¹ := by
        rw [h]; group
      exact (halfRep_eq_of_eq _ (inv_ne_one.mpr y.2.1) hEq).trans (halfRep_inv_of_mem y)

lemma halfSWord_conj_equiv_eq_or_inv {g : ℕ} (η : SWord g) (x : HalfSWord g) :
    (halfSWord_conj_equiv η x).1 = η⁻¹ * x.1 * η ∨
      (halfSWord_conj_equiv η x).1 = (η⁻¹ * x.1 * η)⁻¹ :=
  halfRep_val_eq_or_inv (conj_ne_one η x.2.1)

/-! ### Action at Infinity `actInf` and Exact `SL₂(ℂ)` Identities -/

/-- Image of `∞` under a Möbius transformation `M ∈ SL₂(ℂ)`: `M(∞) = a / c`. -/
noncomputable def actInf (M : MobiusSL2) : ℂ := M.a / M.c

lemma actInf_inv (M : MobiusSL2) : actInf M⁻¹ = -M.d / M.c := by
  simp only [actInf, MobiusSL2.inv_a, MobiusSL2.inv_c, div_neg, neg_div]

lemma denom_eq_c_mul_sub_actInf_inv (M : MobiusSL2) (hc : M.c ≠ 0) (z : ℂ) :
    M.denom z = M.c * (z - actInf M⁻¹) := by
  simp only [MobiusSL2.denom, actInf_inv]
  field_simp [hc]
  ring

lemma act_sub_actInf (M : MobiusSL2) (hc : M.c ≠ 0) {z : ℂ} (hz : M.denom z ≠ 0) :
    M.act z - actInf M = -M.chi z / M.c := by
  have hdet := M.det_eq_one
  simp only [MobiusSL2.act, MobiusSL2.chi, MobiusSL2.denom, actInf] at hz ⊢
  rw [div_sub_div _ _ hz hc,
    show (M.a * z + M.b) * M.c - (M.c * z + M.d) * M.a = -1 by linear_combination -hdet,
    neg_div, neg_div, div_eq_mul_inv, div_eq_mul_inv, mul_inv, one_mul]

lemma act_sub_actInf_eq_chi_sq (M : MobiusSL2) (hc : M.c ≠ 0) {z : ℂ} (hz : M.denom z ≠ 0) :
    M.act z - actInf M = -(z - actInf M⁻¹) * (M.chi z) ^ 2 := by
  rw [act_sub_actInf M hc hz]
  have hden := denom_eq_c_mul_sub_actInf_inv M hc z
  have hchi : M.chi z = (M.denom z)⁻¹ := rfl
  have hsub : z - actInf M⁻¹ ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hden
    exact hz hden
  rw [hchi, hden]
  field_simp [hc, hsub]

lemma actInf_mul (M₁ M₂ : MobiusSL2) (hc₂ : M₂.c ≠ 0)
    (hden : M₁.denom (actInf M₂) ≠ 0) :
    (M₁ * M₂).c ≠ 0 ∧ actInf (M₁ * M₂) = M₁.act (actInf M₂) := by
  have hc_eq : (M₁ * M₂).c = M₂.c * M₁.denom (actInf M₂) := by
    simp only [MobiusSL2.mul_c, MobiusSL2.denom, actInf]
    field_simp [hc₂]
  have ha_eq : (M₁ * M₂).a = M₂.c * (M₁.a * actInf M₂ + M₁.b) := by
    simp only [MobiusSL2.mul_a, actInf]
    field_simp [hc₂]
  refine ⟨by rw [hc_eq]; exact mul_ne_zero hc₂ hden, ?_⟩
  simp only [actInf, MobiusSL2.act, MobiusSL2.denom] at hc_eq ha_eq ⊢
  rw [ha_eq, hc_eq]
  field_simp [hc₂, hden]

/-- Exact Möbius invariance of the cross-ratio for any `M ∈ SL₂(ℂ)`. -/
lemma mobius_crossRatio_inv (M : MobiusSL2) {u₁ u₂ v₁ v₂ : ℂ}
    (hu₁ : M.denom u₁ ≠ 0) (hu₂ : M.denom u₂ ≠ 0)
    (hv₁ : M.denom v₁ ≠ 0) (hv₂ : M.denom v₂ ≠ 0) :
    ((M.act u₁ - M.act v₁) * (M.act u₂ - M.act v₂)) /
      ((M.act u₁ - M.act v₂) * (M.act u₂ - M.act v₁)) =
    ((u₁ - v₁) * (u₂ - v₂)) / ((u₁ - v₂) * (u₂ - v₁)) := by
  rw [MobiusSL2.act_sub_act M hu₁ hv₁, MobiusSL2.act_sub_act M hu₂ hv₂,
    MobiusSL2.act_sub_act M hu₁ hv₂, MobiusSL2.act_sub_act M hu₂ hv₁]
  have hcu₁ : M.chi u₁ ≠ 0 := inv_ne_zero hu₁
  have hcu₂ : M.chi u₂ ≠ 0 := inv_ne_zero hu₂
  have hcv₁ : M.chi v₁ ≠ 0 := inv_ne_zero hv₁
  have hcv₂ : M.chi v₂ ≠ 0 := inv_ne_zero hv₂
  have hprod_ne : M.chi u₁ * M.chi u₂ * M.chi v₁ * M.chi v₂ ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero hcu₁ hcu₂) hcv₁) hcv₂
  have hnum : ((u₁ - v₁) * M.chi u₁ * M.chi v₁) * ((u₂ - v₂) * M.chi u₂ * M.chi v₂) =
      ((u₁ - v₁) * (u₂ - v₂)) * (M.chi u₁ * M.chi u₂ * M.chi v₁ * M.chi v₂) := by ring
  have hden : ((u₁ - v₂) * M.chi u₁ * M.chi v₂) * ((u₂ - v₁) * M.chi u₂ * M.chi v₁) =
      ((u₁ - v₂) * (u₂ - v₁)) * (M.chi u₁ * M.chi u₂ * M.chi v₁ * M.chi v₂) := by ring
  rw [hnum, hden, mul_div_mul_right _ _ hprod_ne]

lemma tendsto_act_cocompact (M : MobiusSL2) (hc : M.c ≠ 0) :
    Tendsto (fun w : ℂ => M.act w) (cocompact ℂ) (𝓝 (actInf M)) := by
  have hsub_tendsto : Tendsto (fun w : ℂ => M.act w - actInf M) (cocompact ℂ) (𝓝 0) := by
    have hnorm_inf : Tendsto (fun w : ℂ => ‖M.c * (M.c * w + M.d)‖) (cocompact ℂ) atTop := by
      have h1 : Tendsto (fun w : ℂ => ‖w‖) (cocompact ℂ) atTop := tendsto_norm_cocompact_atTop
      refine tendsto_atTop.mpr fun B => ?_
      filter_upwards [h1.eventually (eventually_ge_atTop ((max B 0 / ‖M.c‖ + ‖M.d‖) / ‖M.c‖ + 1))]
        with w hw
      have hc_pos : 0 < ‖M.c‖ := norm_pos_iff.mpr hc
      have hlin : max B 0 / ‖M.c‖ + ‖M.d‖ ≤ ‖M.c‖ * ‖w‖ := by
        have hlt : (max B 0 / ‖M.c‖ + ‖M.d‖) / ‖M.c‖ ≤ ‖w‖ := by linarith
        exact (div_le_iff₀' hc_pos).mp hlt
      have htri : ‖M.c * w‖ - ‖M.d‖ ≤ ‖M.c * w + M.d‖ := by
        have := norm_sub_norm_le (M.c * w) (-M.d)
        simpa using this
      rw [norm_mul] at htri ⊢
      have hge : max B 0 / ‖M.c‖ ≤ ‖M.c * w + M.d‖ := by linarith
      have hge2 : max B 0 ≤ ‖M.c‖ * ‖M.c * w + M.d‖ := by
        have := mul_le_mul_of_nonneg_left hge hc_pos.le
        rwa [mul_div_cancel₀ _ hc_pos.ne'] at this
      exact le_trans (le_max_left B 0) hge2
    have hinv_zero : Tendsto (fun w : ℂ => -(1 : ℂ) / (M.c * (M.c * w + M.d))) (cocompact ℂ) (𝓝 0) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      filter_upwards [hnorm_inf.eventually (eventually_gt_atTop (1 / ε))] with w hw
      rw [dist_zero_right, norm_div, norm_neg, norm_one]
      have hpos : 0 < ‖M.c * (M.c * w + M.d)‖ := lt_trans (by positivity) hw
      rw [div_lt_iff₀ hpos]
      have h1 : 1 < ε * ‖M.c * (M.c * w + M.d)‖ := by
        have := (div_lt_iff₀ hε).mp hw
        linarith
      linarith
    refine hinv_zero.congr' ?_
    filter_upwards [tendsto_norm_cocompact_atTop.eventually
      (eventually_gt_atTop (‖M.d‖ / ‖M.c‖ + 1))] with w hw
    have hc_pos : 0 < ‖M.c‖ := norm_pos_iff.mpr hc
    have hden : M.denom w ≠ 0 := by
      intro h0
      have hEq : M.c * w = -M.d := eq_neg_of_add_eq_zero_left h0
      have hnorm : ‖M.c‖ * ‖w‖ = ‖M.d‖ := by
        rw [← norm_mul, hEq, norm_neg]
      have hgt : ‖M.d‖ < ‖M.c‖ * ‖w‖ := by
        have : ‖M.d‖ / ‖M.c‖ < ‖w‖ := by linarith
        exact (div_lt_iff₀' hc_pos).mp this
      linarith
    rw [act_sub_actInf M hc hden]
    simp only [MobiusSL2.chi]
    rw [inv_eq_one_div]
    field_simp [hc, hden]
  have hadd := hsub_tendsto.add (tendsto_const_nhds (x := actInf M))
  simpa only [sub_add_cancel, zero_add] using hadd

/-- For every non-identity Schottky word `γ ≠ 1`, the lower-left entry `(evalSL2 γ).c` is nonzero. -/
theorem evalSL2_c_ne_zero {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) (hcard : 2 ≤ A.card)
    {γ : SWord (A.card - 1)} (hγ : γ ≠ 1) :
    (evalSL2 D A hcard γ).c ≠ 0 := by
  have hnil : γ.1 ≠ [] := fun h => hγ ((SWord.eq_one_iff_val_nil γ).mpr h)
  obtain ⟨s₁, hhead⟩ := Option.ne_none_iff_exists'.mp (List.head?_eq_none_iff.not.mpr hnil)
  obtain ⟨s_last, hlast⟩ := Option.ne_none_iff_exists'.mp (List.getLast?_eq_none_iff.not.mpr hnil)
  intro hc0
  set M := evalSL2 D A hcard γ
  have hdet : M.a * M.d = 1 := by
    have h := M.det_eq_one
    rw [hc0, mul_zero, sub_zero] at h
    exact h
  have ha_ne : M.a ≠ 0 := left_ne_zero_of_mul_eq_one hdet
  have hd_ne : M.d ≠ 0 := right_ne_zero_of_mul_eq_one hdet
  have hq_pos : 0 < ‖M.a / M.d‖ := norm_pos_iff.mpr (div_ne_zero ha_ne hd_ne)
  let R : ℝ := ‖schottkyCenter D A hcard s_last.inv‖ + schottkyRadius D A hcard s_last.inv +
    (‖schottkyCenter D A hcard s₁‖ + schottkyRadius D A hcard s₁ + ‖M.b / M.d‖ + 1) /
      ‖M.a / M.d‖ + 1
  have hR_pos : 0 < R := by
    have h1 : 0 ≤ ‖schottkyCenter D A hcard s_last.inv‖ := norm_nonneg _
    have h2 : 0 < schottkyRadius D A hcard s_last.inv := schottkyRadius_pos D A hcard _
    have h3 : 0 ≤ ‖schottkyCenter D A hcard s₁‖ := norm_nonneg _
    have h4 : 0 < schottkyRadius D A hcard s₁ := schottkyRadius_pos D A hcard _
    have h5 : 0 ≤ ‖M.b / M.d‖ := norm_nonneg _
    have h6 : 0 < (‖schottkyCenter D A hcard s₁‖ + schottkyRadius D A hcard s₁ + ‖M.b / M.d‖ + 1) /
        ‖M.a / M.d‖ := div_pos (by linarith) hq_pos
    linarith
  let z : ℂ := (R : ℂ)
  have hz_not : z ∉ schottkyDisk D A hcard s_last.inv := by
    simp only [schottkyDisk, mem_closedBall, dist_eq_norm, not_le]
    have htri := norm_sub_norm_le z (schottkyCenter D A hcard s_last.inv)
    have hznorm : ‖z‖ = R := by simp [z, Real.norm_of_nonneg hR_pos.le]
    have h1 : 0 ≤ ‖schottkyCenter D A hcard s₁‖ := norm_nonneg _
    have h2 : 0 < schottkyRadius D A hcard s₁ := schottkyRadius_pos D A hcard _
    have h3 : 0 ≤ ‖M.b / M.d‖ := norm_nonneg _
    have h4 : 0 < (‖schottkyCenter D A hcard s₁‖ + schottkyRadius D A hcard s₁ + ‖M.b / M.d‖ + 1) /
        ‖M.a / M.d‖ := div_pos (by linarith) hq_pos
    linarith
  have hpp := evalSL2_ping_pong D A hcard hhead hlast hz_not
  have hact_le : ‖M.act z‖ < ‖schottkyCenter D A hcard s₁‖ + schottkyRadius D A hcard s₁ := by
    have hball := hpp.2
    simp only [schottkyBall, mem_ball, dist_eq_norm] at hball
    have htri := norm_sub_norm_le (M.act z) (schottkyCenter D A hcard s₁)
    linarith
  have hact_eq : M.act z = (M.a / M.d) * z + M.b / M.d := by
    simp only [MobiusSL2.act, hc0, zero_mul, zero_add]
    field_simp [hd_ne]
  have hact_ge : ‖schottkyCenter D A hcard s₁‖ + schottkyRadius D A hcard s₁ + 1 ≤ ‖M.act z‖ := by
    rw [hact_eq]
    have htri : ‖(M.a / M.d) * z‖ - ‖M.b / M.d‖ ≤ ‖(M.a / M.d) * z + M.b / M.d‖ := by
      have := norm_sub_norm_le ((M.a / M.d) * z) (-(M.b / M.d))
      simpa using this
    rw [norm_mul, show ‖z‖ = R by simp [z, Real.norm_of_nonneg hR_pos.le]] at htri
    have hR_ge : (‖schottkyCenter D A hcard s₁‖ + schottkyRadius D A hcard s₁ + ‖M.b / M.d‖ + 1) /
        ‖M.a / M.d‖ ≤ R := by
      have h1 : 0 ≤ ‖schottkyCenter D A hcard s_last.inv‖ := norm_nonneg _
      have h2 : 0 < schottkyRadius D A hcard s_last.inv := schottkyRadius_pos D A hcard _
      linarith
    have hmul := mul_le_mul_of_nonneg_left hR_ge hq_pos.le
    rw [mul_div_cancel₀ _ hq_pos.ne'] at hmul
    linarith
  linarith

/-- For every non-identity Schottky word `γ ≠ 1`, `(evalSL2 γ).act w → actInf (evalSL2 γ)` as
`w → ∞`. -/
theorem tendsto_evalSL2_act_cocompact {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n))
    (hcard : 2 ≤ A.card) {γ : SWord (A.card - 1)} (hγ : γ ≠ 1) :
    Tendsto (fun w : ℂ => (evalSL2 D A hcard γ).act w) (cocompact ℂ)
      (𝓝 (actInf (evalSL2 D A hcard γ))) :=
  tendsto_act_cocompact _ (evalSL2_c_ne_zero D A hcard hγ)

/-- Explicit formula for `actInf (evalGen s)`. -/
lemma actInf_evalGen {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) (hcard : 2 ≤ A.card)
    (s : SignedGen (A.card - 1)) :
    actInf (evalGen D A hcard s) =
      if s.2 then
        circleInv (D.center (refIdx A hcard)) (D.radius (refIdx A hcard))
          (D.center (activeIdx A hcard s.1))
      else
        circleInv (D.center (activeIdx A hcard s.1)) (D.radius (activeIdx A hcard s.1))
          (D.center (refIdx A hcard)) := by
  rcases s with ⟨k, b⟩
  cases b
  · simp only [evalGen, actInf, MobiusSL2.inv_a, MobiusSL2.inv_c, genSL2, circleInv,
      Bool.false_eq_true, ↓reduceIte]
    set z_k := D.center (activeIdx A hcard k)
    set r_k := D.radius (activeIdx A hcard k)
    set z_n := D.center (refIdx A hcard)
    set r_n := D.radius (refIdx A hcard)
    have hd_ne : z_k - z_n ≠ 0 := norm_ne_zero_iff.mp (center_dist_pos D A hcard k).ne'
    have hC0_ne : starRingEnd ℂ (z_k - z_n) ≠ 0 := by
      intro h0; exact hd_ne ((map_eq_zero (starRingEnd ℂ)).mp h0)
    have hsc_ne : ((r_n * r_k : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (mul_pos (D.radius_pos _) (D.radius_pos _)).ne'
    have hconj : starRingEnd ℂ (z_n - z_k) = -starRingEnd ℂ (z_k - z_n) := by
      rw [← map_neg]; congr 1; ring
    rw [hconj, div_neg, div_div_div_cancel_right₀ hsc_ne]
    field_simp [hC0_ne]
    ring
  · simp only [evalGen, actInf, genSL2, circleInv, ↓reduceIte]
    set z_k := D.center (activeIdx A hcard k)
    set r_k := D.radius (activeIdx A hcard k)
    set z_n := D.center (refIdx A hcard)
    set r_n := D.radius (refIdx A hcard)
    have hd_ne : z_k - z_n ≠ 0 := norm_ne_zero_iff.mp (center_dist_pos D A hcard k).ne'
    have hC0_ne : starRingEnd ℂ (z_k - z_n) ≠ 0 := by
      intro h0; exact hd_ne ((map_eq_zero (starRingEnd ℂ)).mp h0)
    have hsc_ne : ((r_n * r_k : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (mul_pos (D.radius_pos _) (D.radius_pos _)).ne'
    rw [div_div_div_cancel_right₀ hsc_ne]
    field_simp [hC0_ne]

/-- Every single generator sends `∞` into the open Schottky ball `schottkyBall s`. -/
lemma actInf_evalGen_mem_schottkyBall {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n))
    (hcard : 2 ≤ A.card) (s : SignedGen (A.card - 1)) :
    actInf (evalGen D A hcard s) ∈ schottkyBall D A hcard s := by
  rw [actInf_evalGen]
  rcases s with ⟨k, b⟩
  cases b
  · simp only [schottkyBall, schottkyCenter, schottkyRadius, Bool.false_eq_true, ↓reduceIte,
      mem_ball, dist_eq_norm]
    have hsep := D.disjoint (activeIdx A hcard k) (refIdx A hcard) (activeIdx_ne_refIdx A hcard k)
    have hgt : D.radius (activeIdx A hcard k) <
        ‖D.center (refIdx A hcard) - D.center (activeIdx A hcard k)‖ := by
      rw [dist_comm, dist_eq_norm] at hsep
      linarith [D.radius_pos (refIdx A hcard)]
    exact circleInv_maps_ext_to_int (D.radius_pos _) hgt
  · simp only [schottkyBall, schottkyCenter, schottkyRadius, ↓reduceIte]
    rw [← mem_ball_iff_circleInv_mem_refImage]
    exact mem_ball_self (D.radius_pos _)

/-- Under `IsSchottkySeparated`, every single generator sends `∞` into the `(3/4)`-shrunken
Schottky disk. -/
lemma actInf_evalGen_mem_scaled_disk {n : ℕ} {D : DiskFamily n} {A : Finset (Fin n)}
    {hcard : 2 ≤ A.card} {ρ : ℝ} (hsep : IsSchottkySeparated D A hcard ρ)
    (s : SignedGen (A.card - 1)) :
    actInf (evalGen D A hcard s) ∈
      closedBall (schottkyCenter D A hcard s) ((3 / 4) * schottkyRadius D A hcard s) := by
  rw [actInf_evalGen]
  rcases s with ⟨k, b⟩
  have hrk_8 : D.radius (activeIdx A hcard k) ≤
      (1 / 8) * ‖D.center (activeIdx A hcard k) - D.center (refIdx A hcard)‖ := by
    simpa [dist_eq_norm] using hsep.radius_le_eighth_dist (activeIdx_mem A hcard k)
      (activeIdx_mem A hcard k) (refIdx_mem A hcard) (activeIdx_ne_refIdx A hcard k)
  have hdk_pos : 0 < ‖D.center (activeIdx A hcard k) - D.center (refIdx A hcard)‖ :=
    center_dist_pos D A hcard k
  cases b
  · simp only [schottkyCenter, schottkyRadius, Bool.false_eq_true, ↓reduceIte,
      mem_closedBall, dist_eq_norm]
    rw [norm_circleInv_sub, norm_sub_rev]
    rw [div_le_iff₀ hdk_pos]
    nlinarith [D.radius_pos (activeIdx A hcard k)]
  · simp only [schottkyCenter, schottkyRadius, ↓reduceIte, mem_closedBall, dist_eq_norm]
    rw [norm_sub_rev, norm_refImageCenter_sub_circleInv_center]
    have hrat : D.radius (activeIdx A hcard k) /
        ‖D.center (activeIdx A hcard k) - D.center (refIdx A hcard)‖ ≤ 1 / 8 :=
      (div_le_iff₀ hdk_pos).mpr (by linarith)
    nlinarith [refImageRadius_pos D A hcard k]

/-- For every non-identity Schottky word `γ` with first letter `s₁`, `actInf (evalSL2 γ)` lies in
the open Schottky ball `schottkyBall s₁`. -/
theorem actInf_evalSL2_mem_schottkyBall {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n))
    (hcard : 2 ≤ A.card) {γ : SWord (A.card - 1)} {s₁ : SignedGen (A.card - 1)}
    (hhead : γ.1.head? = some s₁) :
    actInf (evalSL2 D A hcard γ) ∈ schottkyBall D A hcard s₁ := by
  cases hγ : γ.1 with
  | nil => simp [hγ] at hhead
  | cons s rest =>
    simp only [hγ, List.head?_cons, Option.some.injEq] at hhead
    subst hhead
    cases hrest : rest with
    | nil =>
      have heval : evalSL2 D A hcard γ = evalGen D A hcard s := by
        simp [evalSL2, hγ, hrest, evalList]
      rw [heval]
      exact actInf_evalGen_mem_schottkyBall D A hcard s
    | cons t ws =>
      have hred_all : IsReduced (s :: t :: ws) := by
        have h := γ.2; rw [hγ, hrest] at h; exact h
      let γ_tail : SWord (A.card - 1) := ⟨t :: ws, hred_all.2⟩
      have htail_ne : γ_tail ≠ 1 := by
        intro h; have := congrArg Subtype.val h; simp [γ_tail] at this
      have hc_tail : (evalSL2 D A hcard γ_tail).c ≠ 0 :=
        evalSL2_c_ne_zero D A hcard htail_ne
      obtain ⟨s_last, hlast_tail⟩ := Option.ne_none_iff_exists'.mp
        (List.getLast?_eq_none_iff.not.mpr (List.cons_ne_nil t ws))
      have htail_mem_disk : actInf (evalSL2 D A hcard γ_tail) ∈ schottkyDisk D A hcard t := by
        have htend := tendsto_evalSL2_act_cocompact D A hcard htail_ne
        have hev : ∀ᶠ w in cocompact ℂ, (evalSL2 D A hcard γ_tail).act w ∈ schottkyDisk D A hcard t := by
          filter_upwards [tendsto_norm_cocompact_atTop.eventually
            (eventually_gt_atTop (‖schottkyCenter D A hcard s_last.inv‖ +
              schottkyRadius D A hcard s_last.inv + 1))] with w hw
          have hw_not : w ∉ schottkyDisk D A hcard s_last.inv := by
            simp only [schottkyDisk, mem_closedBall, dist_eq_norm, not_le]
            have htri := norm_sub_norm_le w (schottkyCenter D A hcard s_last.inv)
            linarith
          exact ball_subset_closedBall (evalSL2_ping_pong D A hcard (γ := γ_tail) rfl hlast_tail hw_not).2
        exact isClosed_closedBall.mem_of_tendsto htend hev
      have htail_not : actInf (evalSL2 D A hcard γ_tail) ∉ schottkyDisk D A hcard s.inv :=
        Set.disjoint_left.mp (schottkyDisk_disjoint D A hcard
          (fun h => hred_all.1 (SignedGen.eq_inv_iff.mpr h.symm))) htail_mem_disk
      have hden_s := evalGen_denom_ne_zero_of_notMem D A hcard s htail_not
      have heval : evalSL2 D A hcard γ = evalGen D A hcard s * evalSL2 D A hcard γ_tail := by
        simp [evalSL2, hγ, hrest, evalList, γ_tail]
      rw [heval, (actInf_mul _ _ hc_tail hden_s).2]
      exact evalGen_maps_compl_to_ball D A hcard s htail_not

/-- Under `IsSchottkySeparated`, `actInf (evalSL2 γ)` lies in the `(3/4)`-shrunken Schottky disk
of the first letter `s₁` for EVERY non-identity word `γ`. -/
theorem actInf_evalSL2_mem_scaled_disk {n : ℕ} {D : DiskFamily n} {A : Finset (Fin n)}
    {hcard : 2 ≤ A.card} {ρ : ℝ} (hsep : IsSchottkySeparated D A hcard ρ)
    {γ : SWord (A.card - 1)} {s₁ : SignedGen (A.card - 1)}
    (hhead : γ.1.head? = some s₁) :
    actInf (evalSL2 D A hcard γ) ∈
      closedBall (schottkyCenter D A hcard s₁) ((3 / 4) * schottkyRadius D A hcard s₁) := by
  cases hγ : γ.1 with
  | nil => simp [hγ] at hhead
  | cons s rest =>
    simp only [hγ, List.head?_cons, Option.some.injEq] at hhead
    subst hhead
    cases hrest : rest with
    | nil =>
      have heval : evalSL2 D A hcard γ = evalGen D A hcard s := by
        simp [evalSL2, hγ, hrest, evalList]
      rw [heval]
      exact actInf_evalGen_mem_scaled_disk hsep s
    | cons t ws =>
      have hred_all : IsReduced (s :: t :: ws) := by
        have h := γ.2; rw [hγ, hrest] at h; exact h
      let γ_tail : SWord (A.card - 1) := ⟨t :: ws, hred_all.2⟩
      have htail_ne : γ_tail ≠ 1 := by
        intro h; have := congrArg Subtype.val h; simp [γ_tail] at this
      have hc_tail : (evalSL2 D A hcard γ_tail).c ≠ 0 :=
        evalSL2_c_ne_zero D A hcard htail_ne
      have htail_mem : actInf (evalSL2 D A hcard γ_tail) ∈ schottkyDisk D A hcard t :=
        ball_subset_closedBall (actInf_evalSL2_mem_schottkyBall D A hcard (γ := γ_tail) rfl)
      have hne_ts : t ≠ s.inv := fun h => hred_all.1 (SignedGen.eq_inv_iff.mpr h.symm)
      have htail_not : actInf (evalSL2 D A hcard γ_tail) ∉ schottkyDisk D A hcard s.inv :=
        Set.disjoint_left.mp (schottkyDisk_disjoint D A hcard hne_ts) htail_mem
      have hden_s := evalGen_denom_ne_zero_of_notMem D A hcard s htail_not
      have heval : evalSL2 D A hcard γ = evalGen D A hcard s * evalSL2 D A hcard γ_tail := by
        simp [evalSL2, hγ, hrest, evalList, γ_tail]
      rw [heval, (actInf_mul _ _ hc_tail hden_s).2]
      exact evalGen_maps_other_disk_to_scaled hsep hne_ts htail_mem


/-!
## Section 3: Convergent Schottky–Klein Prime Form `omega_sk` and `omega_inf_sk`
-/

/-! ### Section 3A: Geometric Bounds on `extDomainScaled (7/8)` and `doubleScaledDomain` -/

lemma evalList_append_eq {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) (hcard : 2 ≤ A.card)
    (l₁ l₂ : List (SignedGen (A.card - 1))) :
    evalList D A hcard (l₁ ++ l₂) = evalList D A hcard l₁ * evalList D A hcard l₂ := by
  induction l₁ with
  | nil => simp [evalList]
  | cons s rest ih => simp [evalList, ih, mul_assoc]

lemma isReduced_left_of_append {g : ℕ} :
    ∀ {l₁ l₂ : List (SignedGen g)}, IsReduced (l₁ ++ l₂) → IsReduced l₁
  | [], _, _ => trivial
  | [_], _, _ => trivial
  | _ :: _ :: _, _, h => ⟨h.1, isReduced_left_of_append h.2⟩

lemma isReduced_right_of_append {g : ℕ} :
    ∀ {l₁ l₂ : List (SignedGen g)}, IsReduced (l₁ ++ l₂) → IsReduced l₂
  | [], _, h => h
  | [_], [], _ => trivial
  | [_], _ :: _, h => h.2
  | _ :: b :: rest, l₂, h => isReduced_right_of_append (l₁ := b :: rest) (l₂ := l₂) h.2

lemma isReduced_boundary_of_append {g : ℕ} :
    ∀ {l₁ l₂ : List (SignedGen g)} {s₁ s₂ : SignedGen g},
      IsReduced (l₁ ++ l₂) → l₁.getLast? = some s₁ → l₂.head? = some s₂ → s₁ ≠ s₂.inv
  | [], _, _, _, _, h1, _ => by simp at h1
  | [a], [], _, _, _, _, h2 => by simp at h2
  | [a], b :: _, s₁, s₂, h, h1, h2 => by
    simp only [List.getLast?_singleton, Option.some.injEq] at h1
    simp only [List.head?_cons, Option.some.injEq] at h2
    subst h1; subst h2
    exact h.1
  | _ :: b :: rest, l₂, s₁, s₂, h, h1, h2 => by
    have h1' : (b :: rest).getLast? = some s₁ := by simpa using h1
    exact isReduced_boundary_of_append h.2 h1' h2

lemma evalSL2_denom_ne_zero_on_extDomainScaled {n : ℕ} {D : DiskFamily n} {A : Finset (Fin n)}
    {hcard : 2 ≤ A.card} {ρ : ℝ} (hsep : IsSchottkySeparated D A hcard ρ)
    (γ : SWord (A.card - 1)) {z : ℂ} (hz : z ∈ extDomainScaled D A hcard (7 / 8)) :
    (evalSL2 D A hcard γ).denom z ≠ 0 := by
  obtain ⟨_, _, hbd⟩ := norm_chi_sq_evalSL2_le_on_extDomainScaled hsep
  exact (hbd γ z hz).1

/-- For every word `γ` of length at least `3` and every `z ∈ extDomainScaled (7/8)`,
`(evalSL2 γ).act z` lies strictly inside the `(3/4)`-shrunken disk of the first letter `s₁`. -/
lemma evalSL2_act_mem_scaled_of_length_ge_three {n : ℕ} {D : DiskFamily n} {A : Finset (Fin n)}
    {hcard : 2 ≤ A.card} {ρ : ℝ} (hsep : IsSchottkySeparated D A hcard ρ)
    {γ : SWord (A.card - 1)} {s₁ : SignedGen (A.card - 1)}
    (hhead : γ.1.head? = some s₁) (hlen : 3 ≤ γ.length)
    {z : ℂ} (hz : z ∈ extDomainScaled D A hcard (7 / 8)) :
    (evalSL2 D A hcard γ).act z ∈
      closedBall (schottkyCenter D A hcard s₁) ((3 / 4) * schottkyRadius D A hcard s₁) := by
  cases hγ : γ.1 with
  | nil => simp [hγ] at hhead
  | cons s rest =>
    simp only [hγ, List.head?_cons, Option.some.injEq] at hhead
    subst hhead
    cases hrest : rest with
    | nil =>
      simp [SWord.length, hγ, hrest] at hlen
    | cons t rest2 =>
      cases hrest2 : rest2 with
      | nil =>
        simp [SWord.length, hγ, hrest, hrest2] at hlen
      | cons u rest3 =>
        have hred_all : IsReduced (s :: t :: u :: rest3) := by
          have h := γ.2; rw [hγ, hrest, hrest2] at h; exact h
        rcases List.eq_nil_or_concat (u :: rest3) with hnil | ⟨mid, s_last, hconcat⟩
        · exact absurd hnil (List.cons_ne_nil u rest3)
        · rw [List.concat_eq_append] at hconcat
          have htail_eq : t :: u :: rest3 = (t :: mid) ++ [s_last] := by
            rw [hconcat]; rfl
          have hred_tail : IsReduced ((t :: mid) ++ [s_last]) := by
            rw [← htail_eq]; exact hred_all.2
          have hz_not_last : z ∉ closedBall (schottkyCenter D A hcard s_last.inv)
              ((7 / 8) * schottkyRadius D A hcard s_last.inv) := fun hmem =>
            hz (mem_iUnion.mpr ⟨s_last.inv, hmem⟩)
          have hstep := evalGen_on_scaled_compl hsep s_last hz_not_last
          obtain ⟨s_prev, hprev_last⟩ := Option.ne_none_iff_exists'.mp
            (List.getLast?_eq_none_iff.not.mpr (List.cons_ne_nil t mid))
          have hne_prev_last : s_prev ≠ s_last.inv :=
            isReduced_boundary_of_append hred_tail hprev_last rfl
          have hw₁_not : (evalGen D A hcard s_last).act z ∉ schottkyDisk D A hcard s_prev.inv :=
            hstep.2.2 s_prev.inv (fun h => hne_prev_last (SignedGen.eq_inv_iff.mpr h))
          have hpp := evalList_ping_pong D A hcard (t :: mid) t s_prev
            (isReduced_left_of_append hred_tail) rfl hprev_last hw₁_not
          have heval : evalSL2 D A hcard γ =
              evalGen D A hcard s * (evalList D A hcard (t :: mid) * evalGen D A hcard s_last) := by
            simp only [evalSL2, hγ, hrest, hrest2]
            change evalGen D A hcard s * evalList D A hcard (t :: u :: rest3) = _
            rw [htail_eq, evalList_append_eq]
            simp [evalList]
          have hden_mid : (evalList D A hcard (t :: mid) * evalGen D A hcard s_last).denom z ≠ 0 := by
            rw [MobiusSL2.denom_mul _ _ hstep.1]
            exact mul_ne_zero hpp.1 hstep.1
          rw [heval, MobiusSL2.act_mul _ _ hden_mid, MobiusSL2.act_mul _ _ hstep.1]
          exact evalGen_maps_other_disk_to_scaled hsep
            (fun h => hred_all.1 (SignedGen.eq_inv_iff.mpr h.symm))
            (ball_subset_closedBall hpp.2)

/-- No non-identity Schottky element fixes any point of `extDomainScaled (7/8)`. -/
lemma sub_act_ne_zero_on_extDomainScaled {n : ℕ} {D : DiskFamily n} {A : Finset (Fin n)}
    {hcard : 2 ≤ A.card} {ρ : ℝ} (hsep : IsSchottkySeparated D A hcard ρ)
    {γ : SWord (A.card - 1)} (hγ : γ ≠ 1) {z : ℂ}
    (hz : z ∈ extDomainScaled D A hcard (7 / 8)) :
    z ≠ (evalSL2 D A hcard γ).act z := by
  have hnil : γ.1 ≠ [] := fun h => hγ ((SWord.eq_one_iff_val_nil γ).mpr h)
  obtain ⟨s₁, hhead⟩ := Option.ne_none_iff_exists'.mp (List.head?_eq_none_iff.not.mpr hnil)
  by_cases hlen3 : 3 ≤ γ.length
  · have hmem := evalSL2_act_mem_scaled_of_length_ge_three hsep hhead hlen3 hz
    intro heq
    apply hz
    refine mem_iUnion.mpr ⟨s₁, ?_⟩
    rw [heq]
    exact closedBall_subset_closedBall (by nlinarith [schottkyRadius_pos D A hcard s₁]) hmem
  · push Not at hlen3
    cases hγ1 : γ.1 with
    | nil => exact absurd hγ1 hnil
    | cons s rest =>
      cases hrest : rest with
      | nil =>
        have heval : evalSL2 D A hcard γ = evalGen D A hcard s := by
          simp [evalSL2, hγ1, hrest, evalList]
        rw [heval]
        by_cases hzs : z ∈ schottkyDisk D A hcard s
        · have hmem := evalGen_maps_other_disk_to_scaled hsep (SignedGen.inv_ne_self s).symm hzs
          intro heq
          apply hz
          refine mem_iUnion.mpr ⟨s, ?_⟩
          rw [heq]
          exact closedBall_subset_closedBall (by nlinarith [schottkyRadius_pos D A hcard s]) hmem
        · by_cases hzsi : z ∈ schottkyDisk D A hcard s.inv
          · have hz_not_78 : z ∉ closedBall (schottkyCenter D A hcard s.inv)
                ((7 / 8) * schottkyRadius D A hcard s.inv) := fun h => hz (mem_iUnion.mpr ⟨s.inv, h⟩)
            have hstep := evalGen_on_scaled_compl hsep s hz_not_78
            intro heq
            exact hstep.2.2 s.inv (SignedGen.inv_ne_self s) (heq ▸ hzsi)
          · have hmem := evalGen_maps_compl_to_ball D A hcard s hzsi
            intro heq
            exact hzs (heq ▸ ball_subset_closedBall hmem)
      | cons t rest2 =>
        cases hrest2 : rest2 with
        | cons u rest3 =>
          have : 3 ≤ γ.length := by simp [SWord.length, hγ1, hrest, hrest2]
          omega
        | nil =>
          have hred : IsReduced [s, t] := by
            have h := γ.2; rw [hγ1, hrest, hrest2] at h; exact h
          have hne_st : s ≠ t.inv := hred.1
          have heval : evalSL2 D A hcard γ = evalGen D A hcard s * evalGen D A hcard t := by
            simp [evalSL2, hγ1, hrest, hrest2, evalList]
          by_cases hzs : z ∈ schottkyDisk D A hcard s
          · have hmem := evalSL2_maps_other_disk_to_scaled hsep (γ := γ) (s₁ := s) (s_last := t)
              (by simp [hγ1]) (by simp [hγ1, hrest, hrest2]) hne_st hzs
            intro heq
            apply hz
            refine mem_iUnion.mpr ⟨s, ?_⟩
            rw [heq]
            exact closedBall_subset_closedBall (by nlinarith [schottkyRadius_pos D A hcard s]) hmem
          · have hz_not_78 : z ∉ closedBall (schottkyCenter D A hcard t.inv)
                ((7 / 8) * schottkyRadius D A hcard t.inv) := fun h => hz (mem_iUnion.mpr ⟨t.inv, h⟩)
            have hstep := evalGen_on_scaled_compl hsep t hz_not_78
            have hw_not : (evalGen D A hcard t).act z ∉ schottkyDisk D A hcard s.inv :=
              hstep.2.2 s.inv (fun h => hne_st (SignedGen.eq_inv_iff.mpr h))
            have hmem := evalGen_maps_compl_to_ball D A hcard s hw_not
            intro heq
            rw [heval, MobiusSL2.act_mul _ _ hstep.1] at heq
            exact hzs (heq ▸ ball_subset_closedBall hmem)

/-- For every `z₀ ∈ extDomainScaled (7/8)`, there exists `δ > 0` such that `ball z₀ δ ⊆ extDomainScaled (7/8)`
and `δ ≤ ‖z - (evalSL2 γ).act z‖` uniformly for all `z ∈ ball z₀ δ` and all `γ ≠ 1`. -/
lemma exists_ball_sub_act_dist_ge {n : ℕ} {D : DiskFamily n} {A : Finset (Fin n)}
    {hcard : 2 ≤ A.card} {ρ : ℝ} (hsep : IsSchottkySeparated D A hcard ρ)
    {z₀ : ℂ} (hz₀ : z₀ ∈ extDomainScaled D A hcard (7 / 8)) :
    ∃ δ : ℝ, 0 < δ ∧ ball z₀ δ ⊆ extDomainScaled D A hcard (7 / 8) ∧
      ∀ (γ : SWord (A.card - 1)), γ ≠ 1 → ∀ z ∈ ball z₀ δ,
        δ ≤ ‖z - (evalSL2 D A hcard γ).act z‖ := by
  have hg_pos : 0 < A.card - 1 := by omega
  let s₀ : SignedGen (A.card - 1) := (⟨0, hg_pos⟩, true)
  have huniv : (Finset.univ : Finset (SignedGen (A.card - 1))).Nonempty := ⟨s₀, Finset.mem_univ _⟩
  let R_min : ℝ := Finset.univ.inf' huniv (schottkyRadius D A hcard)
  have hR_min_pos : 0 < R_min := by
    rw [Finset.lt_inf'_iff]; intro s _; exact schottkyRadius_pos D A hcard s
  obtain ⟨r₀, hr₀_pos, hr₀_sub⟩ := Metric.isOpen_iff.mp (isOpen_extDomainScaled D A hcard (7 / 8)) z₀ hz₀
  let F_short : Finset (SWord (A.card - 1)) :=
    SWord.wordsOfLength (A.card - 1) 1 ∪ SWord.wordsOfLength (A.card - 1) 2
  have hF_ne_one : ∀ γ ∈ F_short, γ ≠ 1 := by
    intro γ hγ h1
    simp only [F_short, Finset.mem_union, SWord.mem_wordsOfLength_iff, h1, SWord.length_one] at hγ
    omega
  have hcont_short : ∀ γ ∈ F_short,
      ∃ ε > 0, ∀ z ∈ ball z₀ ε, ε ≤ ‖z - (evalSL2 D A hcard γ).act z‖ := by
    intro γ hγ
    have hγ1 : γ ≠ 1 := hF_ne_one γ hγ
    set M := evalSL2 D A hcard γ
    have hden0 : M.denom z₀ ≠ 0 := evalSL2_denom_ne_zero_on_extDomainScaled hsep γ hz₀
    have hdiff_pos : 0 < ‖z₀ - M.act z₀‖ :=
      norm_pos_iff.mpr (sub_ne_zero.mpr (sub_act_ne_zero_on_extDomainScaled hsep hγ1 hz₀))
    have hcont : ContinuousAt (fun z : ℂ => ‖z - M.act z‖) z₀ := by
      have hact : ContinuousAt (fun z : ℂ => M.act z) z₀ :=
        (MobiusSL2.hasDerivAt_act M hden0).continuousAt
      exact (continuousAt_id.sub hact).norm
    have hev : ∀ᶠ z in 𝓝 z₀, ‖z₀ - M.act z₀‖ / 2 < ‖z - M.act z‖ :=
      hcont.eventually (Ioi_mem_nhds (half_lt_self hdiff_pos))
    obtain ⟨r₁, hr₁_pos, hr₁⟩ := Metric.eventually_nhds_iff.mp hev
    refine ⟨min r₁ (‖z₀ - M.act z₀‖ / 2), lt_min hr₁_pos (half_pos hdiff_pos), fun z hz => ?_⟩
    have hz1 : dist z z₀ < r₁ := lt_of_lt_of_le (mem_ball.mp hz) (min_le_left _ _)
    exact le_trans (min_le_right _ _) (hr₁ hz1).le
  choose εf hεf_pos hεf_bd using hcont_short
  -- Combine finitely many positive radii using Finset induction
  have hfin : ∃ δ₁ : ℝ, 0 < δ₁ ∧ ∀ γ ∈ F_short, ∀ z ∈ ball z₀ δ₁,
      δ₁ ≤ ‖z - (evalSL2 D A hcard γ).act z‖ := by
    classical
    by_cases hne : F_short.Nonempty
    · let δ₁ := F_short.attach.inf' (Finset.Nonempty.attach hne) (fun x => εf x.1 x.2)
      have hδ₁_pos : 0 < δ₁ := by
        rw [Finset.lt_inf'_iff]; intro x _; exact hεf_pos x.1 x.2
      refine ⟨δ₁, hδ₁_pos, fun γ hγ z hz => ?_⟩
      have hle : δ₁ ≤ εf γ hγ :=
        Finset.inf'_le (f := fun x : {x // x ∈ F_short} => εf x.1 x.2) (Finset.mem_attach _ ⟨γ, hγ⟩)
      exact hle.trans (hεf_bd γ hγ z (ball_subset_ball hle hz))
    · refine ⟨1, one_pos, fun γ hγ => absurd ⟨γ, hγ⟩ hne⟩
  obtain ⟨δ₁, hδ₁_pos, hδ₁_bd⟩ := hfin
  let δ : ℝ := min (min r₀ ((1 / 8) * R_min)) δ₁
  have hδ_pos : 0 < δ := lt_min (lt_min hr₀_pos (by positivity)) hδ₁_pos
  have hδ_r₀ : δ ≤ r₀ := (min_le_left _ _).trans (min_le_left _ _)
  have hδ_R : δ ≤ (1 / 8) * R_min := (min_le_left _ _).trans (min_le_right _ _)
  have hδ_1 : δ ≤ δ₁ := min_le_right _ _
  refine ⟨δ, hδ_pos, (ball_subset_ball hδ_r₀).trans hr₀_sub, fun γ hγ z hz => ?_⟩
  have hz_ext : z ∈ extDomainScaled D A hcard (7 / 8) :=
    hr₀_sub (ball_subset_ball hδ_r₀ hz)
  by_cases hlen3 : 3 ≤ γ.length
  · have hnil : γ.1 ≠ [] := fun h => hγ ((SWord.eq_one_iff_val_nil γ).mpr h)
    obtain ⟨s₁, hhead⟩ := Option.ne_none_iff_exists'.mp (List.head?_eq_none_iff.not.mpr hnil)
    have hact_mem := evalSL2_act_mem_scaled_of_length_ge_three hsep hhead hlen3 hz_ext
    have hz_not : z ∉ closedBall (schottkyCenter D A hcard s₁) ((7 / 8) * schottkyRadius D A hcard s₁) :=
      fun h => hz_ext (mem_iUnion.mpr ⟨s₁, h⟩)
    rw [mem_closedBall, not_le, dist_eq_norm] at hz_not
    rw [mem_closedBall, dist_eq_norm] at hact_mem
    have htri := dist_triangle z ((evalSL2 D A hcard γ).act z) (schottkyCenter D A hcard s₁)
    simp only [dist_eq_norm] at htri
    have hR_le : R_min ≤ schottkyRadius D A hcard s₁ :=
      Finset.inf'_le (schottkyRadius D A hcard) (Finset.mem_univ s₁)
    linarith
  · have hlen_pos : 1 ≤ γ.length := by
      rcases Nat.eq_zero_or_pos γ.length with h0 | hpos
      · exact absurd ((SWord.eq_one_iff_val_nil γ).mpr (List.eq_nil_of_length_eq_zero h0)) hγ
      · exact hpos
    have hmemF : γ ∈ F_short := by
      simp only [F_short, Finset.mem_union, SWord.mem_wordsOfLength_iff]
      omega
    exact hδ_1.trans (hδ₁_bd γ hmemF z (ball_subset_ball hδ_1 hz))

/-- Pointwise uniform distance lower bound `δ ≤ ‖w - (evalSL2 γ).act w‖` over all `γ ≠ 1`. -/
lemma exists_dist_sub_act_ge {n : ℕ} {D : DiskFamily n} {A : Finset (Fin n)}
    {hcard : 2 ≤ A.card} {ρ : ℝ} (hsep : IsSchottkySeparated D A hcard ρ)
    {w : ℂ} (hw : w ∈ extDomainScaled D A hcard (7 / 8)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (γ : SWord (A.card - 1)), γ ≠ 1 → δ ≤ ‖w - (evalSL2 D A hcard γ).act w‖ := by
  obtain ⟨δ, hδ_pos, _, hbd⟩ := exists_ball_sub_act_dist_ge hsep hw
  exact ⟨δ, hδ_pos, fun γ hγ => hbd γ hγ w (mem_ball_self hδ_pos)⟩

/-- Uniform bound on all Schottky disks `schottkyDisk s`. -/
lemma exists_schottkyDisks_bound {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n))
    (hcard : 2 ≤ A.card) :
    ∃ M_disk : ℝ, 0 < M_disk ∧
      ∀ (s : SignedGen (A.card - 1)) (u : ℂ), u ∈ schottkyDisk D A hcard s → ‖u‖ ≤ M_disk := by
  have hg_pos : 0 < A.card - 1 := by omega
  let s₀ : SignedGen (A.card - 1) := (⟨0, hg_pos⟩, true)
  have huniv : (Finset.univ : Finset (SignedGen (A.card - 1))).Nonempty := ⟨s₀, Finset.mem_univ _⟩
  let M_disk : ℝ := Finset.univ.sup' huniv (fun s => ‖schottkyCenter D A hcard s‖ + schottkyRadius D A hcard s)
  have hM_pos : 0 < M_disk := by
    have h0 : 0 < ‖schottkyCenter D A hcard s₀‖ + schottkyRadius D A hcard s₀ :=
      add_pos_of_nonneg_of_pos (norm_nonneg _) (schottkyRadius_pos D A hcard s₀)
    exact lt_of_lt_of_le h0 (Finset.le_sup'
      (fun s => ‖schottkyCenter D A hcard s‖ + schottkyRadius D A hcard s) (Finset.mem_univ s₀))
  refine ⟨M_disk, hM_pos, fun s u hu => ?_⟩
  rw [schottkyDisk, mem_closedBall, dist_eq_norm] at hu
  have htri : ‖u‖ ≤ ‖u - schottkyCenter D A hcard s‖ + ‖schottkyCenter D A hcard s‖ := by
    simpa [sub_add_cancel] using norm_add_le (u - schottkyCenter D A hcard s) (schottkyCenter D A hcard s)
  have hle : ‖schottkyCenter D A hcard s‖ + schottkyRadius D A hcard s ≤ M_disk :=
    Finset.le_sup' (fun s => ‖schottkyCenter D A hcard s‖ + schottkyRadius D A hcard s) (Finset.mem_univ s)
  linarith

/-- Uniform geometric bound on `‖(evalSL2 γ).c‖⁻¹` and `‖(evalSL2 γ).act z - actInf (evalSL2 γ)‖`
on `extDomainScaled (7/8)`. -/
lemma exists_evalSL2_c_inv_and_act_sub_actInf_bound {n : ℕ} {D : DiskFamily n} {A : Finset (Fin n)}
    {hcard : 2 ≤ A.card} {ρ : ℝ} (hsep : IsSchottkySeparated D A hcard ρ) :
    ∃ C_c : ℝ, 0 < C_c ∧
      (∀ (γ : SWord (A.card - 1)), γ ≠ 1 →
        ‖(evalSL2 D A hcard γ).c‖⁻¹ ^ 2 ≤ C_c * ρ ^ γ.length) ∧
      (∀ (γ : SWord (A.card - 1)) (z : ℂ), γ ≠ 1 → z ∈ extDomainScaled D A hcard (7 / 8) →
        ‖(evalSL2 D A hcard γ).act z - actInf (evalSL2 D A hcard γ)‖ ≤ C_c * ρ ^ γ.length) := by
  obtain ⟨C₀, hC₀_pos, hchi⟩ := norm_chi_sq_evalSL2_le_on_extDomainScaled hsep
  obtain ⟨M_disk, hM_pos, hdisk⟩ := exists_schottkyDisks_bound D A hcard
  let z_n := D.center (refIdx A hcard)
  have hzn_ext : z_n ∈ extDomainScaled D A hcard (7 / 8) :=
    extDomain_subset_extDomainScaled D A hcard (by norm_num) (refCenter_mem_extDomain D A hcard)
  let K : ℝ := ‖z_n‖ + M_disk + 1
  have hK_pos : 0 < K := by positivity
  have hK_ge_one : 1 ≤ K := by
    have h1 : 0 ≤ ‖z_n‖ := norm_nonneg _
    linarith
  let C_c : ℝ := K ^ 2 * C₀
  have hCc_pos : 0 < C_c := by positivity
  have hc_inv_formula : ∀ (γ : SWord (A.card - 1)), γ ≠ 1 →
      ‖(evalSL2 D A hcard γ).c‖⁻¹ ≤ K * ‖(evalSL2 D A hcard γ).chi z_n‖ := by
    intro γ hγ
    set M := evalSL2 D A hcard γ
    have hc_ne : M.c ≠ 0 := evalSL2_c_ne_zero D A hcard hγ
    have hden_ne : M.denom z_n ≠ 0 := (hchi γ z_n hzn_ext).1
    have hinv_ne : γ⁻¹ ≠ 1 := inv_ne_one.mpr hγ
    have hnil_inv : γ⁻¹.1 ≠ [] := fun h => hinv_ne ((SWord.eq_one_iff_val_nil γ⁻¹).mpr h)
    obtain ⟨s_inv, hhead_inv⟩ := Option.ne_none_iff_exists'.mp
      (List.head?_eq_none_iff.not.mpr hnil_inv)
    have hact_mem : actInf M⁻¹ ∈ schottkyDisk D A hcard s_inv := by
      have : M⁻¹ = evalSL2 D A hcard γ⁻¹ := (evalSL2_inv D A hcard γ).symm
      rw [this]
      exact ball_subset_closedBall (actInf_evalSL2_mem_schottkyBall D A hcard hhead_inv)
    have hact_le : ‖actInf M⁻¹‖ ≤ M_disk := hdisk s_inv _ hact_mem
    have hdist_le : ‖z_n - actInf M⁻¹‖ ≤ K := by
      have htri := norm_sub_le z_n (actInf M⁻¹)
      linarith
    have hden_eq := denom_eq_c_mul_sub_actInf_inv M hc_ne z_n
    have hinv_eq : M.c⁻¹ = (z_n - actInf M⁻¹) * M.chi z_n := by
      change M.c⁻¹ = (z_n - actInf M⁻¹) * (M.denom z_n)⁻¹
      rw [hden_eq, mul_inv]
      have hsub_ne : z_n - actInf M⁻¹ ≠ 0 := by
        intro h0; rw [h0, mul_zero] at hden_eq; exact hden_ne hden_eq
      field_simp [hc_ne, hsub_ne]
    calc
      ‖M.c‖⁻¹ = ‖M.c⁻¹‖ := (norm_inv _).symm
      _ = ‖z_n - actInf M⁻¹‖ * ‖M.chi z_n‖ := by rw [hinv_eq, norm_mul]
      _ ≤ K * ‖M.chi z_n‖ := mul_le_mul_of_nonneg_right hdist_le (norm_nonneg _)
  refine ⟨C_c, hCc_pos, ?_, ?_⟩
  · intro γ hγ
    have h1 := hc_inv_formula γ hγ
    have h2 := (hchi γ z_n hzn_ext).2
    have hsq : ‖(evalSL2 D A hcard γ).c‖⁻¹ ^ 2 ≤ (K * ‖(evalSL2 D A hcard γ).chi z_n‖) ^ 2 :=
      pow_le_pow_left₀ (inv_nonneg.mpr (norm_nonneg _)) h1 2
    rw [mul_pow] at hsq
    calc
      ‖(evalSL2 D A hcard γ).c‖⁻¹ ^ 2
          ≤ K ^ 2 * ‖(evalSL2 D A hcard γ).chi z_n‖ ^ 2 := hsq
      _ ≤ K ^ 2 * (C₀ * ρ ^ γ.length) := mul_le_mul_of_nonneg_left h2 (sq_nonneg K)
      _ = C_c * ρ ^ γ.length := by ring
  · intro γ z hγ hz
    set M := evalSL2 D A hcard γ
    have hc_ne : M.c ≠ 0 := evalSL2_c_ne_zero D A hcard hγ
    have hden_ne : M.denom z ≠ 0 := (hchi γ z hz).1
    rw [act_sub_actInf M hc_ne hden_ne, norm_div, norm_neg, div_eq_mul_inv]
    have h1 := hc_inv_formula γ hγ
    have hprod_le : ‖M.chi z‖ * ‖M.chi z_n‖ ≤ C₀ * ρ ^ γ.length := by
      have ha := (hchi γ z hz).2
      have hb := (hchi γ z_n hzn_ext).2
      have hsq : (‖M.chi z‖ * ‖M.chi z_n‖) ^ 2 ≤ (C₀ * ρ ^ γ.length) ^ 2 := by
        rw [mul_pow, sq (C₀ * ρ ^ γ.length)]
        exact mul_le_mul ha hb (sq_nonneg _) (mul_nonneg hC₀_pos.le (pow_nonneg hsep.rho_pos.le _))
      nlinarith [norm_nonneg (M.chi z), norm_nonneg (M.chi z_n),
        mul_nonneg hC₀_pos.le (pow_nonneg hsep.rho_pos.le γ.length)]
    have hK_le : K ≤ K ^ 2 := by nlinarith
    calc
      ‖M.chi z‖ * ‖M.c‖⁻¹
          ≤ ‖M.chi z‖ * (K * ‖M.chi z_n‖) := mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
      _ = K * (‖M.chi z‖ * ‖M.chi z_n‖) := by ring
      _ ≤ K * (C₀ * ρ ^ γ.length) := mul_le_mul_of_nonneg_left hprod_le hK_pos.le
      _ ≤ K ^ 2 * (C₀ * ρ ^ γ.length) :=
          mul_le_mul_of_nonneg_right hK_le (mul_nonneg hC₀_pos.le (pow_nonneg hsep.rho_pos.le _))
      _ = C_c * ρ ^ γ.length := by ring


/-! ### Bridge to `doubleScaledDomain` and `IsInteriorAtScale` (`SchottkyFayAbstract`) -/

lemma sfaActiveIdx_eq_activeIdx {n : ℕ} (A : Finset (Fin n)) (hcard : 2 ≤ A.card)
    (k : Fin (A.card - 1)) : sfaActiveIdx A hcard k = activeIdx A hcard k := rfl

lemma sfaRefIdx_eq_refIdx {n : ℕ} (A : Finset (Fin n)) (hcard : 2 ≤ A.card) :
    sfaRefIdx A hcard = refIdx A hcard := rfl

lemma σ_n_eq_circleInv {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) (hcard : 2 ≤ A.card)
    (z : ℂ) :
    σ_n D A hcard z = circleInv (D.center (refIdx A hcard)) (D.radius (refIdx A hcard)) z := by
  simp only [σ_n, circleInv, sfaRefIdx_eq_refIdx, Complex.ofReal_pow]

/-- Under `IsSchottkySeparated`, every `lam ∈ (1, 16 / 15]` satisfies
`doubleScaledDomain D A hcard lam ⊆ extDomainScaled D A hcard (7 / 8)`. -/
theorem doubleScaledDomain_subset_extDomainScaled {n : ℕ} {D : DiskFamily n} {A : Finset (Fin n)}
    {hcard : 2 ≤ A.card} {ρ : ℝ} (hsep : IsSchottkySeparated D A hcard ρ)
    {lam : ℝ} (hlam1 : 1 < lam) (hlam_le : lam ≤ 16 / 15) :
    doubleScaledDomain D A hcard lam ⊆ extDomainScaled D A hcard (7 / 8) := by
  have hlam_pos : 0 < lam := by linarith
  have href_in_half : ∀ k : Fin (A.card - 1),
      closedBall (refImageCenter D A hcard k) (refImageRadius D A hcard k) ⊆
        closedBall (D.center (refIdx A hcard)) ((1 / 2) * D.radius (refIdx A hcard)) := by
    intro k w hw
    rw [mem_closedBall, dist_eq_norm] at hw ⊢
    set z_k := D.center (activeIdx A hcard k)
    set r_k := D.radius (activeIdx A hcard k)
    set z_n := D.center (refIdx A hcard)
    set r_n := D.radius (refIdx A hcard)
    set d_k := ‖z_k - z_n‖
    have hrk_pos : 0 < r_k := D.radius_pos _
    have hrn_pos : 0 < r_n := D.radius_pos _
    have hdk_pos : 0 < d_k := center_dist_pos D A hcard k
    have hα_pos : 0 < d_k ^ 2 - r_k ^ 2 := center_dist_sq_sub_radius_sq_pos D A hcard k
    have hrk_8 : r_k ≤ (1 / 8) * d_k := by
      simpa [dist_eq_norm] using hsep.radius_le_eighth_dist (activeIdx_mem A hcard k)
        (activeIdx_mem A hcard k) (refIdx_mem A hcard) (activeIdx_ne_refIdx A hcard k)
    have hrn_8 : r_n ≤ (1 / 8) * d_k := by
      simpa [dist_eq_norm] using hsep.radius_le_eighth_dist (refIdx_mem A hcard)
        (activeIdx_mem A hcard k) (refIdx_mem A hcard) (activeIdx_ne_refIdx A hcard k)
    have hα_ge : (63 / 64) * d_k ^ 2 ≤ d_k ^ 2 - r_k ^ 2 := by nlinarith
    have hcent : ‖refImageCenter D A hcard k - z_n‖ ≤ (1 / 4) * r_n := by
      have heq : refImageCenter D A hcard k - z_n =
          ((r_n ^ 2 / (d_k ^ 2 - r_k ^ 2) : ℝ) : ℂ) * (z_k - z_n) := by
        simp [refImageCenter, z_k, r_k, z_n, r_n, d_k]
      rw [heq, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      change r_n ^ 2 / (d_k ^ 2 - r_k ^ 2) * d_k ≤ (1 / 4) * r_n
      rw [div_mul_eq_mul_div, div_le_iff₀ hα_pos]
      have h1 : (63 / 256) * r_n * d_k ^ 2 ≤ (1 / 4) * r_n * (d_k ^ 2 - r_k ^ 2) := by
        nlinarith [mul_le_mul_of_nonneg_left hα_ge hrn_pos.le]
      have h2 : r_n ^ 2 * d_k ≤ (1 / 8) * r_n * d_k ^ 2 := by
        nlinarith [mul_le_mul_of_nonneg_left hrn_8 (mul_nonneg hrn_pos.le hdk_pos.le)]
      have h3 : 0 < r_n * d_k ^ 2 := by positivity
      linarith
    have hrad : refImageRadius D A hcard k ≤ (1 / 4) * r_n := by
      change r_n ^ 2 * r_k / (d_k ^ 2 - r_k ^ 2) ≤ (1 / 4) * r_n
      rw [div_le_iff₀ hα_pos]
      have h1 : (63 / 256) * r_n * d_k ^ 2 ≤ (1 / 4) * r_n * (d_k ^ 2 - r_k ^ 2) := by
        nlinarith [mul_le_mul_of_nonneg_left hα_ge hrn_pos.le]
      have h2 : r_n ^ 2 * r_k ≤ (1 / 64) * r_n * d_k ^ 2 := by
        have hmul : r_n * r_k ≤ (1 / 64) * d_k ^ 2 := by nlinarith
        nlinarith [mul_le_mul_of_nonneg_left hmul hrn_pos.le]
      have h3 : 0 < r_n * d_k ^ 2 := by positivity
      linarith
    have htri := dist_triangle w (refImageCenter D A hcard k) z_n
    simp only [dist_eq_norm] at htri
    linarith
  rintro z ((hz | ⟨w, hw, rfl⟩) | rfl)
  · intro hmem
    simp only [mem_iUnion] at hmem
    rcases hmem with ⟨⟨k, b⟩, hs⟩
    cases b
    · have hk := (Set.mem_iInter₂.mp hz) (activeIdx A hcard k) (activeIdx_mem A hcard k)
      simp only [Set.mem_ofPred_eq, dist_eq_norm] at hk
      simp only [schottkyCenter, schottkyRadius, Bool.false_eq_true, ↓reduceIte,
        mem_closedBall, dist_eq_norm] at hs
      have h78 : (7 / 8 : ℝ) * D.radius (activeIdx A hcard k) ≤
          D.radius (activeIdx A hcard k) / lam := by
        rw [le_div_iff₀ hlam_pos]
        nlinarith [D.radius_pos (activeIdx A hcard k)]
      linarith
    · have hn := (Set.mem_iInter₂.mp hz) (refIdx A hcard) (refIdx_mem A hcard)
      simp only [Set.mem_ofPred_eq, dist_eq_norm] at hn
      have hsub : closedBall (refImageCenter D A hcard k) ((7 / 8) * refImageRadius D A hcard k) ⊆
          closedBall (refImageCenter D A hcard k) (refImageRadius D A hcard k) :=
        closedBall_subset_closedBall (by nlinarith [refImageRadius_pos D A hcard k])
      have hhalf := href_in_half k (hsub hs)
      rw [mem_closedBall, dist_eq_norm] at hhalf
      have h12 : (1 / 2 : ℝ) * D.radius (refIdx A hcard) ≤ D.radius (refIdx A hcard) / lam := by
        rw [le_div_iff₀ hlam_pos]
        nlinarith [D.radius_pos (refIdx A hcard)]
      linarith
  · have hw_ne : w ≠ D.center (refIdx A hcard) :=
      ne_refCenter_of_mem_scaledDomain D A hcard hlam_pos hw
    intro hmem
    simp only [mem_iUnion] at hmem
    rcases hmem with ⟨⟨k, b⟩, hs⟩
    set z_k := D.center (activeIdx A hcard k)
    set r_k := D.radius (activeIdx A hcard k)
    set z_n := D.center (refIdx A hcard)
    set r_n := D.radius (refIdx A hcard)
    set d_k := ‖z_k - z_n‖
    have hrk_pos : 0 < r_k := D.radius_pos _
    have hrn_pos : 0 < r_n := D.radius_pos _
    have hdk_pos : 0 < d_k := center_dist_pos D A hcard k
    have hrk_8 : r_k ≤ (1 / 8) * d_k := by
      simpa [dist_eq_norm] using hsep.radius_le_eighth_dist (activeIdx_mem A hcard k)
        (activeIdx_mem A hcard k) (refIdx_mem A hcard) (activeIdx_ne_refIdx A hcard k)
    have hrn_8 : r_n ≤ (1 / 8) * d_k := by
      simpa [dist_eq_norm] using hsep.radius_le_eighth_dist (refIdx_mem A hcard)
        (activeIdx_mem A hcard k) (refIdx_mem A hcard) (activeIdx_ne_refIdx A hcard k)
    rw [σ_n_eq_circleInv] at hs
    cases b
    · simp only [schottkyCenter, schottkyRadius, Bool.false_eq_true, ↓reduceIte,
        mem_closedBall, dist_eq_norm] at hs
      have hn := (Set.mem_iInter₂.mp hw) (refIdx A hcard) (refIdx_mem A hcard)
      simp only [Set.mem_ofPred_eq, dist_eq_norm] at hn
      have hdist_σ : ‖circleInv z_n r_n w - z_n‖ < lam * r_n := by
        rw [norm_circleInv_sub, div_lt_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hw_ne))]
        have h1 := (div_lt_iff₀ hlam_pos).mp hn
        nlinarith
      have htri := dist_triangle z_k (circleInv z_n r_n w) z_n
      rw [dist_comm z_k (circleInv z_n r_n w)] at htri
      simp only [dist_eq_norm] at htri
      nlinarith
    · simp only [schottkyCenter, schottkyRadius, ↓reduceIte, mem_closedBall, dist_eq_norm] at hs
      have hk := (Set.mem_iInter₂.mp hw) (activeIdx A hcard k) (activeIdx_mem A hcard k)
      simp only [Set.mem_ofPred_eq, dist_eq_norm] at hk
      have hα_pos : 0 < d_k ^ 2 - r_k ^ 2 := center_dist_sq_sub_radius_sq_pos D A hcard k
      have hEq := norm_circleInv_sub_refImageCenter_sq D A hcard k hw_ne
      by_cases hwk : r_k ≤ ‖w - z_k‖
      · have hnn : 0 ≤ ‖w - z_k‖ ^ 2 - r_k ^ 2 := by nlinarith
        have hfac_nn : 0 ≤ r_n ^ 4 / (‖w - z_n‖ ^ 2 * (d_k ^ 2 - r_k ^ 2)) := by positivity
        have hge : 0 ≤ ‖circleInv z_n r_n w - refImageCenter D A hcard k‖ ^ 2 -
            refImageRadius D A hcard k ^ 2 := by
          rw [hEq]; exact mul_nonneg hfac_nn hnn
        nlinarith [refImageRadius_pos D A hcard k,
          norm_nonneg (circleInv z_n r_n w - refImageCenter D A hcard k)]
      · push Not at hwk
        have hwn_ge : (7 / 8) * d_k ≤ ‖w - z_n‖ := by
          have htri := dist_triangle z_k w z_n
          rw [dist_comm z_k w] at htri
          simp only [dist_eq_norm] at htri
          linarith
        have hwn_pos : 0 < ‖w - z_n‖ := by linarith
        have hdiff_le : r_k ^ 2 - ‖w - z_k‖ ^ 2 < (31 / 256) * r_k ^ 2 := by
          have hgt : (15 / 16) * r_k < ‖w - z_k‖ := by
            have h1 : (15 / 16) * r_k ≤ r_k / lam := by
              rw [le_div_iff₀ hlam_pos]; nlinarith
            linarith
          nlinarith [norm_nonneg (w - z_k)]
        have hlhs_le : refImageRadius D A hcard k ^ 2 -
            ‖circleInv z_n r_n w - refImageCenter D A hcard k‖ ^ 2 <
            (15 / 64) * refImageRadius D A hcard k ^ 2 := by
          have hneg : refImageRadius D A hcard k ^ 2 -
              ‖circleInv z_n r_n w - refImageCenter D A hcard k‖ ^ 2 =
              (r_n ^ 4 / (‖w - z_n‖ ^ 2 * (d_k ^ 2 - r_k ^ 2))) * (r_k ^ 2 - ‖w - z_k‖ ^ 2) := by
            linarith [hEq]
          rw [hneg]
          have hcoef_pos : 0 < r_n ^ 4 / (‖w - z_n‖ ^ 2 * (d_k ^ 2 - r_k ^ 2)) := by positivity
          have hstep1 := mul_lt_mul_of_pos_left hdiff_le hcoef_pos
          have hR_eq : (r_n ^ 4 / (‖w - z_n‖ ^ 2 * (d_k ^ 2 - r_k ^ 2))) * ((31 / 256) * r_k ^ 2) =
              refImageRadius D A hcard k ^ 2 * ((31 / 256) * ((d_k ^ 2 - r_k ^ 2) / ‖w - z_n‖ ^ 2)) := by
            change _ = (r_n ^ 2 * r_k / (d_k ^ 2 - r_k ^ 2)) ^ 2 * _
            field_simp [hwn_pos.ne', hα_pos.ne']
          have hrat : (d_k ^ 2 - r_k ^ 2) / ‖w - z_n‖ ^ 2 ≤ 64 / 49 := by
            rw [div_le_iff₀ (sq_pos_of_pos hwn_pos)]
            have hsq_wn : ((7 / 8) * d_k) ^ 2 ≤ ‖w - z_n‖ ^ 2 := by nlinarith
            nlinarith
          have hRsq_pos : 0 < refImageRadius D A hcard k ^ 2 :=
            sq_pos_of_pos (refImageRadius_pos D A hcard k)
          nlinarith
        nlinarith [norm_nonneg (circleInv z_n r_n w - refImageCenter D A hcard k)]
  · exact extDomain_subset_extDomainScaled D A hcard (by norm_num) (refCenter_mem_extDomain D A hcard)


/-- Strictly interior points `IsInteriorAtScale D A hcard lam w` (`1 < lam ≤ 16 / 15`) have
no nontrivial Schottky translate inside `doubleScaledDomain D A hcard lam`. -/
theorem ne_evalSL2_act_of_isInteriorAtScale {n : ℕ} {D : DiskFamily n} {A : Finset (Fin n)}
    {hcard : 2 ≤ A.card} {ρ : ℝ} (hsep : IsSchottkySeparated D A hcard ρ)
    {lam : ℝ} (hlam1 : 1 < lam) (hlam_le : lam ≤ 16 / 15)
    {w z : ℂ} (hw : IsInteriorAtScale D A hcard lam w)
    (hz : z ∈ doubleScaledDomain D A hcard lam)
    {γ : SWord (A.card - 1)} (hγ : γ ≠ 1) :
    z ≠ (evalSL2 D A hcard γ).act w := by
  have hlam_pos : 0 < lam := by linarith
  have hw_extDomain : w ∈ extDomain D A hcard := by
    rcases hw with hw_out | ⟨hw_ne, hσ_out⟩ | rfl
    · intro hmem
      simp only [mem_iUnion] at hmem
      rcases hmem with ⟨⟨k, b⟩, hs⟩
      cases b
      · have hk := hw_out (activeIdx A hcard k) (activeIdx_mem A hcard k)
        simp only [schottkyDisk, schottkyCenter, schottkyRadius, Bool.false_eq_true, ↓reduceIte,
          mem_closedBall] at hs
        nlinarith [D.radius_pos (activeIdx A hcard k)]
      · have hn := hw_out (refIdx A hcard) (refIdx_mem A hcard)
        have hball := refImage_subset_ball_ref D A hcard k hs
        rw [mem_ball] at hball
        nlinarith [D.radius_pos (refIdx A hcard)]
    · intro hmem
      simp only [mem_iUnion] at hmem
      rcases hmem with ⟨⟨k, b⟩, hs⟩
      have hσ_mem := (mem_schottkyDisk_iff_circleInv_mem_inv D A hcard (k, b) w).mp hs
      rw [← σ_n_eq_circleInv] at hσ_mem
      cases b
      · have hn := hσ_out (refIdx A hcard) (refIdx_mem A hcard)
        have hball := refImage_subset_ball_ref D A hcard k hσ_mem
        rw [mem_ball] at hball
        nlinarith [D.radius_pos (refIdx A hcard)]
      · have hk := hσ_out (activeIdx A hcard k) (activeIdx_mem A hcard k)
        simp only [schottkyDisk, schottkyCenter, schottkyRadius, SignedGen.inv, Bool.not_true,
          Bool.false_eq_true, ↓reduceIte, mem_closedBall] at hσ_mem
        nlinarith [D.radius_pos (activeIdx A hcard k)]
    · exact refCenter_mem_extDomain D A hcard
  have hz_ext78 : z ∈ extDomainScaled D A hcard (7 / 8) :=
    doubleScaledDomain_subset_extDomainScaled hsep hlam1 hlam_le hz
  intro heq
  cases hγ1 : γ.1 with
  | nil => exact hγ ((SWord.eq_one_iff_val_nil γ).mpr hγ1)
  | cons s rest =>
    cases hrest : rest with
    | cons t ws =>
      have hred_all : IsReduced (s :: t :: ws) := by
        have h := γ.2; rw [hγ1, hrest] at h; exact h
      obtain ⟨s_last, hlast_tail⟩ := Option.ne_none_iff_exists'.mp
        (List.getLast?_eq_none_iff.not.mpr (List.cons_ne_nil t ws))
      have hw_not_last : w ∉ schottkyDisk D A hcard s_last.inv := fun hm =>
        hw_extDomain (mem_iUnion.mpr ⟨s_last.inv, hm⟩)
      have hpp := evalList_ping_pong D A hcard (t :: ws) t s_last hred_all.2 rfl hlast_tail hw_not_last
      have heval : evalSL2 D A hcard γ = evalGen D A hcard s * evalList D A hcard (t :: ws) := by
        simp [evalSL2, hγ1, hrest, evalList]
      rw [heval, MobiusSL2.act_mul _ _ hpp.1] at heq
      have hmem34 := evalGen_maps_other_disk_to_scaled hsep
        (fun h => hred_all.1 (SignedGen.eq_inv_iff.mpr h.symm)) (ball_subset_closedBall hpp.2)
      apply hz_ext78
      refine mem_iUnion.mpr ⟨s, ?_⟩
      rw [heq]
      exact closedBall_subset_closedBall (by nlinarith [schottkyRadius_pos D A hcard s]) hmem34
    | nil =>
      have heval : evalSL2 D A hcard γ = evalGen D A hcard s := by
        simp [evalSL2, hγ1, hrest, evalList]
      rw [heval] at heq
      rcases s with ⟨k, b⟩
      set z_k := D.center (activeIdx A hcard k)
      set r_k := D.radius (activeIdx A hcard k)
      set z_n := D.center (refIdx A hcard)
      set r_n := D.radius (refIdx A hcard)
      set d_k := ‖z_k - z_n‖
      have hrk_pos : 0 < r_k := D.radius_pos _
      have hrn_pos : 0 < r_n := D.radius_pos _
      have hdk_pos : 0 < d_k := center_dist_pos D A hcard k
      have hrk_8 : r_k ≤ (1 / 8) * d_k := by
        simpa [dist_eq_norm] using hsep.radius_le_eighth_dist (activeIdx_mem A hcard k)
          (activeIdx_mem A hcard k) (refIdx_mem A hcard) (activeIdx_ne_refIdx A hcard k)
      have hrn_8 : r_n ≤ (1 / 8) * d_k := by
        simpa [dist_eq_norm] using hsep.radius_le_eighth_dist (refIdx_mem A hcard)
          (activeIdx_mem A hcard k) (refIdx_mem A hcard) (activeIdx_ne_refIdx A hcard k)
      have hden_s : (evalGen D A hcard (k, b)).denom w ≠ 0 :=
        evalGen_denom_ne_zero_of_notMem D A hcard (k, b)
          (fun hm => hw_extDomain (mem_iUnion.mpr ⟨SignedGen.inv (k, b), hm⟩))
      have hball_s : z ∈ schottkyBall D A hcard (k, b) := by
        rw [heq]
        exact evalGen_maps_compl_to_ball D A hcard (k, b)
          (fun hm => hw_extDomain (mem_iUnion.mpr ⟨SignedGen.inv (k, b), hm⟩))
      cases b
      · simp only [evalGen, Bool.false_eq_true, ↓reduceIte] at heq hden_s
        simp only [schottkyBall, schottkyCenter, schottkyRadius, Bool.false_eq_true, ↓reduceIte,
          mem_ball, dist_eq_norm] at hball_s
        have hz_scaled : z ∈ scaledDomain D A lam := by
          rcases hz with (hz_sc | ⟨u, hu, rfl⟩) | rfl
          · exact hz_sc
          · exfalso
            have hu_ne : u ≠ z_n := ne_refCenter_of_mem_scaledDomain D A hcard hlam_pos hu
            have hn := (Set.mem_iInter₂.mp hu) (refIdx A hcard) (refIdx_mem A hcard)
            simp only [Set.mem_ofPred_eq, dist_eq_norm] at hn
            rw [σ_n_eq_circleInv] at hball_s
            have hdist_σ : ‖circleInv z_n r_n u - z_n‖ < lam * r_n := by
              rw [norm_circleInv_sub, div_lt_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hu_ne))]
              have h1 := (div_lt_iff₀ hlam_pos).mp hn
              nlinarith
            have htri := dist_triangle z_k (circleInv z_n r_n u) z_n
            rw [dist_comm z_k (circleInv z_n r_n u)] at htri
            simp only [dist_eq_norm] at htri
            nlinarith
          · exfalso
            change ‖z_n - z_k‖ < r_k at hball_s
            have htri : d_k = ‖z_n - z_k‖ := norm_sub_rev z_k z_n
            linarith
        have hzk_gt : r_k / lam < ‖z - z_k‖ := by
          have hk := (Set.mem_iInter₂.mp hz_scaled) (activeIdx A hcard k) (activeIdx_mem A hcard k)
          simpa [dist_eq_norm] using hk
        by_cases hwn : w = z_n
        · subst hwn
          rw [act_genSL2_inv_refCenter] at heq
          rw [heq, sub_self, norm_zero] at hzk_gt
          linarith [div_pos hrk_pos hlam_pos]
        · rw [act_genSL2_inv D A hcard k hwn hden_s] at heq
          have hσw_ne : circleInv z_n r_n w ≠ z_k := by
            intro h0
            have hmem : w ∈ schottkyDisk D A hcard (k, true) := by
              rw [mem_schottkyDisk_iff_circleInv_mem_inv]
              simp only [schottkyDisk, schottkyCenter, schottkyRadius, SignedGen.inv, Bool.not_true,
                Bool.false_eq_true, ↓reduceIte, mem_closedBall, dist_eq_norm]
              rw [show circleInv (D.center (refIdx A hcard)) (D.radius (refIdx A hcard)) w =
                D.center (activeIdx A hcard k) from h0, sub_self, norm_zero]
              exact hrk_pos.le
            exact hw_extDomain (mem_iUnion.mpr ⟨(k, true), hmem⟩)
          have hσw_lt : ‖circleInv z_n r_n w - z_k‖ < lam * r_k := by
            rw [heq, norm_circleInv_sub] at hzk_gt
            have hpos := norm_pos_iff.mpr (sub_ne_zero.mpr hσw_ne)
            have h1 := (lt_div_iff₀ hpos).mp hzk_gt
            rw [div_mul_eq_mul_div, div_lt_iff₀ hlam_pos] at h1
            nlinarith
          rcases hw with hw_out | ⟨_, hσ_out⟩ | rfl
          · have hwn_gt := hw_out (refIdx A hcard) (refIdx_mem A hcard)
            rw [dist_eq_norm] at hwn_gt
            have hσw_n : ‖circleInv z_n r_n w - z_n‖ < r_n :=
              circleInv_maps_ext_to_int hrn_pos (by nlinarith)
            have htri := dist_triangle z_k (circleInv z_n r_n w) z_n
            rw [dist_comm z_k (circleInv z_n r_n w)] at htri
            simp only [dist_eq_norm] at htri
            nlinarith
          · have hk := hσ_out (activeIdx A hcard k) (activeIdx_mem A hcard k)
            rw [σ_n_eq_circleInv, dist_eq_norm] at hk
            linarith
          · exact hwn rfl
      · simp only [evalGen, ↓reduceIte] at heq hden_s
        simp only [schottkyBall, schottkyCenter, schottkyRadius, ↓reduceIte] at hball_s
        have hwk_ne : w ≠ z_k := fun h0 =>
          hw_extDomain (mem_iUnion.mpr ⟨(k, false), by
            simp only [schottkyDisk, schottkyCenter, schottkyRadius, Bool.false_eq_true, ↓reduceIte,
              mem_closedBall]
            rw [h0, dist_self]
            exact hrk_pos.le⟩)
        have hz_ne_zn : z ≠ z_n := fun h0 => by
          have hmem : z ∈ closedBall (refImageCenter D A hcard k) (refImageRadius D A hcard k) :=
            ball_subset_closedBall hball_s
          rw [h0] at hmem
          exact refCenter_notMem_refImage D A hcard k hmem
        have hz_in_half : ‖z - z_n‖ < (1 / 2) * r_n := by
          have hα_pos : 0 < d_k ^ 2 - r_k ^ 2 := center_dist_sq_sub_radius_sq_pos D A hcard k
          have hα_ge : (63 / 64) * d_k ^ 2 ≤ d_k ^ 2 - r_k ^ 2 := by nlinarith
          have hcent : ‖refImageCenter D A hcard k - z_n‖ < (1 / 4) * r_n := by
            have heq_c : refImageCenter D A hcard k - z_n =
                ((r_n ^ 2 / (d_k ^ 2 - r_k ^ 2) : ℝ) : ℂ) * (z_k - z_n) := by
              simp [refImageCenter, z_k, r_k, z_n, r_n, d_k]
            rw [heq_c, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
            change r_n ^ 2 / (d_k ^ 2 - r_k ^ 2) * d_k < (1 / 4) * r_n
            rw [div_mul_eq_mul_div, div_lt_iff₀ hα_pos]
            have h1 : (63 / 256) * r_n * d_k ^ 2 ≤ (1 / 4) * r_n * (d_k ^ 2 - r_k ^ 2) := by
              nlinarith [mul_le_mul_of_nonneg_left hα_ge hrn_pos.le]
            have h2 : r_n ^ 2 * d_k ≤ (1 / 8) * r_n * d_k ^ 2 := by
              nlinarith [mul_le_mul_of_nonneg_left hrn_8 (mul_nonneg hrn_pos.le hdk_pos.le)]
            have h3 : 0 < r_n * d_k ^ 2 := by positivity
            linarith
          have hrad : refImageRadius D A hcard k < (1 / 4) * r_n := by
            change r_n ^ 2 * r_k / (d_k ^ 2 - r_k ^ 2) < (1 / 4) * r_n
            rw [div_lt_iff₀ hα_pos]
            have h1 : (63 / 256) * r_n * d_k ^ 2 ≤ (1 / 4) * r_n * (d_k ^ 2 - r_k ^ 2) := by
              nlinarith [mul_le_mul_of_nonneg_left hα_ge hrn_pos.le]
            have h2 : r_n ^ 2 * r_k ≤ (1 / 64) * r_n * d_k ^ 2 := by
              have hmul : r_n * r_k ≤ (1 / 64) * d_k ^ 2 := by nlinarith
              nlinarith [mul_le_mul_of_nonneg_left hmul hrn_pos.le]
            have h3 : 0 < r_n * d_k ^ 2 := by positivity
            linarith
          rw [mem_ball, dist_eq_norm] at hball_s
          have htri := dist_triangle z (refImageCenter D A hcard k) z_n
          simp only [dist_eq_norm] at htri
          linarith
        have hσz_scaled : circleInv z_n r_n z ∈ scaledDomain D A lam := by
          rcases hz with (hz_sc | ⟨u, hu, hu_eq⟩) | hzn_eq
          · exfalso
            have hn := (Set.mem_iInter₂.mp hz_sc) (refIdx A hcard) (refIdx_mem A hcard)
            simp only [Set.mem_ofPred_eq, dist_eq_norm] at hn
            have h12 : (1 / 2) * r_n ≤ r_n / lam := by rw [le_div_iff₀ hlam_pos]; nlinarith
            linarith
          · have hu_ne : u ≠ z_n := ne_refCenter_of_mem_scaledDomain D A hcard hlam_pos hu
            rw [← hu_eq, σ_n_eq_circleInv, circleInv_involutive hrn_pos.ne' hu_ne]
            exact hu
          · exact absurd hzn_eq hz_ne_zn
        rw [act_genSL2 D A hcard k hwk_ne hden_s] at heq
        have hσk_ne_zn : circleInv z_k r_k w ≠ z_n := by
          intro h0
          have hdist : ‖circleInv z_k r_k w - z_k‖ = d_k := by rw [h0, norm_sub_rev]
          have hwk_gt : r_k < ‖w - z_k‖ := by
            have hnot : w ∉ schottkyDisk D A hcard (k, false) := fun hm =>
              hw_extDomain (mem_iUnion.mpr ⟨(k, false), hm⟩)
            simpa [schottkyDisk, schottkyCenter, schottkyRadius, mem_closedBall, dist_eq_norm] using hnot
          have hlt := circleInv_maps_ext_to_int hrk_pos hwk_gt
          linarith
        have hσz_eq : circleInv z_n r_n z = circleInv z_k r_k w := by
          rw [heq, circleInv_involutive hrn_pos.ne' hσk_ne_zn]
        rw [hσz_eq] at hσz_scaled
        have hσk_gt : r_k / lam < ‖circleInv z_k r_k w - z_k‖ := by
          have hk := (Set.mem_iInter₂.mp hσz_scaled) (activeIdx A hcard k) (activeIdx_mem A hcard k)
          simpa [dist_eq_norm] using hk
        have hwk_lt : ‖w - z_k‖ < lam * r_k := by
          rw [norm_circleInv_sub] at hσk_gt
          have hpos := norm_pos_iff.mpr (sub_ne_zero.mpr hwk_ne)
          have h1 := (lt_div_iff₀ hpos).mp hσk_gt
          rw [div_mul_eq_mul_div, div_lt_iff₀ hlam_pos] at h1
          nlinarith
        rcases hw with hw_out | ⟨hw_ne, hσ_out⟩ | rfl
        · have hk := hw_out (activeIdx A hcard k) (activeIdx_mem A hcard k)
          rw [dist_eq_norm] at hk
          linarith
        · have hσn := hσ_out (refIdx A hcard) (refIdx_mem A hcard)
          rw [σ_n_eq_circleInv, dist_eq_norm] at hσn
          have hwn_lt : ‖w - z_n‖ < r_n := by
            have hinv := circleInv_maps_ext_to_int hrn_pos (by nlinarith : r_n < ‖circleInv z_n r_n w - z_n‖)
            have hw_ne' : w ≠ z_n := hw_ne
            rwa [circleInv_involutive hrn_pos.ne' hw_ne'] at hinv
          have htri := dist_triangle z_k w z_n
          rw [dist_comm z_k w] at htri
          simp only [dist_eq_norm] at htri
          nlinarith
        · change ‖z_n - z_k‖ < lam * r_k at hwk_lt
          have hrev : ‖z_n - z_k‖ = d_k := norm_sub_rev z_n z_k
          nlinarith


/-! ### Section 3B: Definitions and Algebraic Identities of `omega_sk` and `omega_inf_sk` -/

/-- The `γ`-th cross-ratio factor of the Schottky–Klein prime form `ω(z, w)`. -/
noncomputable def omegaFactor {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) (hcard : 2 ≤ A.card)
    (z w : ℂ) (γ : SWord (A.card - 1)) : ℂ :=
  ((z - (evalSL2 D A hcard γ).act w) * (w - (evalSL2 D A hcard γ).act z)) /
    ((z - (evalSL2 D A hcard γ).act z) * (w - (evalSL2 D A hcard γ).act w))

/-- Infinite product part `∏'_{γ ∈ HalfSWord} omegaFactor z w γ` of the Schottky–Klein prime form. -/
noncomputable def omegaProd {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) (hcard : 2 ≤ A.card)
    (z w : ℂ) : ℂ :=
  ∏' γ : HalfSWord (A.card - 1), omegaFactor D A hcard z w γ.1

/-- The Schottky–Klein prime form `ω(z, w) = (z - w) * ∏'_{γ ∈ HalfSWord} omegaFactor z w γ`. -/
noncomputable def omega_sk {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) (hcard : 2 ≤ A.card)
    (z w : ℂ) : ℂ :=
  (z - w) * omegaProd D A hcard z w

/-- The `γ`-th factor `(z - γ(∞)) / (z - γ(z))` of the infinity-normalized prime form `ω_∞(z)`. -/
noncomputable def omegaInfFactor {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) (hcard : 2 ≤ A.card)
    (z : ℂ) (γ : SWord (A.card - 1)) : ℂ :=
  (z - actInf (evalSL2 D A hcard γ)) / (z - (evalSL2 D A hcard γ).act z)

/-- The infinity-normalized Schottky–Klein prime form `ω_∞(z) = ∏'_{γ ∈ HalfSWord} omegaInfFactor z γ`. -/
noncomputable def omega_inf_sk {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) (hcard : 2 ≤ A.card)
    (z : ℂ) : ℂ :=
  ∏' γ : HalfSWord (A.card - 1), omegaInfFactor D A hcard z γ.1

lemma omegaFactor_symm {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) (hcard : 2 ≤ A.card)
    (z w : ℂ) (γ : SWord (A.card - 1)) :
    omegaFactor D A hcard w z γ = omegaFactor D A hcard z w γ := by
  simp only [omegaFactor]; ring

lemma omegaFactor_diag {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) (hcard : 2 ≤ A.card)
    {w : ℂ} {γ : SWord (A.card - 1)} (hne : w ≠ (evalSL2 D A hcard γ).act w) :
    omegaFactor D A hcard w w γ = 1 := by
  simp only [omegaFactor]
  exact div_self (mul_ne_zero (sub_ne_zero.mpr hne) (sub_ne_zero.mpr hne))

/-- Exact inverse invariance `omegaFactor z w γ⁻¹ = omegaFactor z w γ` by Möbius cross-ratio
invariance. -/
lemma omegaFactor_inv {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) (hcard : 2 ≤ A.card)
    {z w : ℂ} {γ : SWord (A.card - 1)}
    (hz : (evalSL2 D A hcard γ).denom z ≠ 0)
    (hw : (evalSL2 D A hcard γ).denom w ≠ 0)
    (hz_inv : (evalSL2 D A hcard γ⁻¹).denom z ≠ 0)
    (hw_inv : (evalSL2 D A hcard γ⁻¹).denom w ≠ 0) :
    omegaFactor D A hcard z w γ⁻¹ = omegaFactor D A hcard z w γ := by
  set M := evalSL2 D A hcard γ
  have hMinv : evalSL2 D A hcard γ⁻¹ = M⁻¹ := evalSL2_inv D A hcard γ
  rw [hMinv] at hz_inv hw_inv
  have hden1 : M.denom (M⁻¹.act w) ≠ 0 := by
    have := MobiusSL2.denom_inv_act_ne_zero M⁻¹ hw_inv
    rwa [inv_inv] at this
  have hden2 : M.denom (M⁻¹.act z) ≠ 0 := by
    have := MobiusSL2.denom_inv_act_ne_zero M⁻¹ hz_inv
    rwa [inv_inv] at this
  have hact1 : M.act (M⁻¹.act w) = w := by
    have := MobiusSL2.act_inv M⁻¹ hw_inv; rwa [inv_inv] at this
  have hact2 : M.act (M⁻¹.act z) = z := by
    have := MobiusSL2.act_inv M⁻¹ hz_inv; rwa [inv_inv] at this
  have hcr := mobius_crossRatio_inv M hz hw hden1 hden2
  rw [hact1, hact2] at hcr
  simp only [omegaFactor, hMinv]
  rw [← hcr]
  congr 1 <;> ring

/-- Exact conjugation invariance of `omegaFactor`: `omegaFactor (η z) (η w) γ = omegaFactor z w (η⁻¹ * γ * η)`. -/
lemma omegaFactor_conj {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) (hcard : 2 ≤ A.card)
    {z w : ℂ} {η γ : SWord (A.card - 1)}
    (hηz : (evalSL2 D A hcard η).denom z ≠ 0)
    (hηw : (evalSL2 D A hcard η).denom w ≠ 0)
    (hγz : (evalSL2 D A hcard γ).denom ((evalSL2 D A hcard η).act z) ≠ 0)
    (hγw : (evalSL2 D A hcard γ).denom ((evalSL2 D A hcard η).act w) ≠ 0)
    (hcz : (evalSL2 D A hcard (η⁻¹ * γ * η)).denom z ≠ 0)
    (hcw : (evalSL2 D A hcard (η⁻¹ * γ * η)).denom w ≠ 0) :
    omegaFactor D A hcard ((evalSL2 D A hcard η).act z) ((evalSL2 D A hcard η).act w) γ =
      omegaFactor D A hcard z w (η⁻¹ * γ * η) := by
  set E := evalSL2 D A hcard η
  set G := evalSL2 D A hcard γ
  set C := evalSL2 D A hcard (η⁻¹ * γ * η)
  have hEC : E * C = G * E := by
    change evalSL2 D A hcard η * evalSL2 D A hcard (η⁻¹ * γ * η) =
      evalSL2 D A hcard γ * evalSL2 D A hcard η
    rw [← evalSL2_mul, ← evalSL2_mul]
    congr 1; group
  have hden_Cz : E.denom (C.act z) ≠ 0 := by
    intro h0
    have h1 : (E * C).denom z = 0 := by rw [MobiusSL2.denom_mul _ _ hcz, h0, zero_mul]
    rw [hEC, MobiusSL2.denom_mul _ _ hηz] at h1
    exact mul_ne_zero hγz hηz h1
  have hden_Cw : E.denom (C.act w) ≠ 0 := by
    intro h0
    have h1 : (E * C).denom w = 0 := by rw [MobiusSL2.denom_mul _ _ hcw, h0, zero_mul]
    rw [hEC, MobiusSL2.denom_mul _ _ hηw] at h1
    exact mul_ne_zero hγw hηw h1
  have hact_Cz : E.act (C.act z) = G.act (E.act z) := by
    rw [← MobiusSL2.act_mul _ _ hcz, hEC, MobiusSL2.act_mul _ _ hηz]
  have hact_Cw : E.act (C.act w) = G.act (E.act w) := by
    rw [← MobiusSL2.act_mul _ _ hcw, hEC, MobiusSL2.act_mul _ _ hηw]
  have hcr := mobius_crossRatio_inv E hηz hηw hden_Cw hden_Cz
  rw [hact_Cw, hact_Cz] at hcr
  exact hcr

/-- Exact 1-line algebraic identity for `omegaFactor z w γ - 1`. -/
lemma omegaFactor_sub_one {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) (hcard : 2 ≤ A.card)
    {z w : ℂ} {γ : SWord (A.card - 1)}
    (hz : (evalSL2 D A hcard γ).denom z ≠ 0)
    (hw : (evalSL2 D A hcard γ).denom w ≠ 0)
    (hzz : z ≠ (evalSL2 D A hcard γ).act z)
    (hww : w ≠ (evalSL2 D A hcard γ).act w) :
    omegaFactor D A hcard z w γ - 1 =
      -((z - w) ^ 2 * (evalSL2 D A hcard γ).chi z * (evalSL2 D A hcard γ).chi w) /
        ((z - (evalSL2 D A hcard γ).act z) * (w - (evalSL2 D A hcard γ).act w)) := by
  set M := evalSL2 D A hcard γ
  have hden : (z - M.act z) * (w - M.act w) ≠ 0 :=
    mul_ne_zero (sub_ne_zero.mpr hzz) (sub_ne_zero.mpr hww)
  simp only [omegaFactor]
  rw [div_sub_one hden]
  congr 1
  have hact := MobiusSL2.act_sub_act M hz hw
  calc
    (z - M.act w) * (w - M.act z) - (z - M.act z) * (w - M.act w)
        = -(z - w) * (M.act z - M.act w) := by ring
    _ = -(z - w) * ((z - w) * M.chi z * M.chi w) := by rw [hact]
    _ = -((z - w) ^ 2 * M.chi z * M.chi w) := by ring

/-- Exact inverse invariance `omegaInfFactor z γ⁻¹ = omegaInfFactor z γ`. -/
lemma omegaInfFactor_inv {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) (hcard : 2 ≤ A.card)
    {z : ℂ} {γ : SWord (A.card - 1)} (hγ : γ ≠ 1)
    (hz : (evalSL2 D A hcard γ).denom z ≠ 0)
    (hz_inv : (evalSL2 D A hcard γ⁻¹).denom z ≠ 0) :
    omegaInfFactor D A hcard z γ⁻¹ = omegaInfFactor D A hcard z γ := by
  set M := evalSL2 D A hcard γ
  have hMinv : evalSL2 D A hcard γ⁻¹ = M⁻¹ := evalSL2_inv D A hcard γ
  have hc : M.c ≠ 0 := evalSL2_c_ne_zero D A hcard hγ
  rw [hMinv] at hz_inv
  simp only [omegaInfFactor, hMinv]
  have h1 : z - M.act z = (M.c * z ^ 2 + (M.d - M.a) * z - M.b) / M.denom z := by
    simp only [MobiusSL2.act, MobiusSL2.denom] at hz ⊢
    rw [eq_div_iff hz, sub_mul, div_mul_cancel₀ _ hz]; ring
  have h2 : z - M⁻¹.act z = -(M.c * z ^ 2 + (M.d - M.a) * z - M.b) / M⁻¹.denom z := by
    simp only [MobiusSL2.act, MobiusSL2.denom, MobiusSL2.inv_a, MobiusSL2.inv_b,
      MobiusSL2.inv_c, MobiusSL2.inv_d] at hz_inv ⊢
    rw [eq_div_iff hz_inv, sub_mul, div_mul_cancel₀ _ hz_inv]; ring
  have hnum1 : z - actInf M = M⁻¹.denom z / (-M.c) := by
    simp only [actInf, MobiusSL2.denom, MobiusSL2.inv_c, MobiusSL2.inv_d]
    field_simp [hc]; ring
  have hnum2 : z - actInf M⁻¹ = M.denom z / M.c := by
    rw [actInf_inv]; simp only [MobiusSL2.denom]
    field_simp [hc]; ring
  rw [h1, h2, hnum1, hnum2]
  set Q := M.c * z ^ 2 + (M.d - M.a) * z - M.b
  by_cases hQ : Q = 0
  · simp [hQ]
  · field_simp [hc, hz, hz_inv, hQ]

lemma omegaInfFactor_sub_one {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) (hcard : 2 ≤ A.card)
    {z : ℂ} {γ : SWord (A.card - 1)} (hzz : z ≠ (evalSL2 D A hcard γ).act z) :
    omegaInfFactor D A hcard z γ - 1 =
      ((evalSL2 D A hcard γ).act z - actInf (evalSL2 D A hcard γ)) /
        (z - (evalSL2 D A hcard γ).act z) := by
  simp only [omegaInfFactor]
  rw [div_sub_one (sub_ne_zero.mpr hzz)]
  congr 1; ring


/-! ### Section 3C: Summability, Holomorphicity, Nonvanishing, and Asymptotics of `omega_sk` & `omega_inf_sk` -/

lemma summable_halfSWord_geom {g : ℕ} {ρ : ℝ} (hρ0 : 0 ≤ ρ)
    (hρ1 : ((2 * g - 1 : ℕ) : ℝ) * ρ < 1) {M : ℝ} (hM : 0 ≤ M) :
    Summable (fun γ : HalfSWord g => M * ρ ^ γ.1.length) := by
  have hfull : Summable (fun w : SWord g => M * ρ ^ w.length) :=
    SWord.summable_of_geom_bound hM hρ0 hρ1 (fun _ => mul_nonneg hM (pow_nonneg hρ0 _))
      (fun _ => le_rfl)
  exact hfull.comp_injective Subtype.val_injective

/-- Local uniform geometric majorant for `omegaFactor z w γ - 1` on `ball z₀ δ`. -/
lemma exists_ball_omegaFactor_sub_one_le {n : ℕ} {D : DiskFamily n} {A : Finset (Fin n)}
    {hcard : 2 ≤ A.card} {ρ : ℝ} (hsep : IsSchottkySeparated D A hcard ρ)
    {z₀ w : ℂ} (hz₀ : z₀ ∈ extDomainScaled D A hcard (7 / 8))
    (hw : w ∈ extDomainScaled D A hcard (7 / 8)) :
    ∃ (δ M : ℝ), 0 < δ ∧ 0 ≤ M ∧ ball z₀ δ ⊆ extDomainScaled D A hcard (7 / 8) ∧
      ∀ (γ : HalfSWord (A.card - 1)) (z : ℂ), z ∈ ball z₀ δ →
        ‖omegaFactor D A hcard z w γ.1 - 1‖ ≤ M * ρ ^ γ.1.length := by
  obtain ⟨δ₁, hδ₁_pos, hball_sub, hdist₁⟩ := exists_ball_sub_act_dist_ge hsep hz₀
  obtain ⟨δ₂, hδ₂_pos, hdist₂⟩ := exists_dist_sub_act_ge hsep hw
  obtain ⟨C₀, hC₀_pos, hchi⟩ := norm_chi_sq_evalSL2_le_on_extDomainScaled hsep
  let R : ℝ := ‖z₀ - w‖ + δ₁
  have hR_nn : 0 ≤ R := by positivity
  let M : ℝ := R ^ 2 * C₀ / (δ₁ * δ₂)
  refine ⟨δ₁, M, hδ₁_pos, by positivity, hball_sub, fun γ z hz => ?_⟩
  have hz_ext : z ∈ extDomainScaled D A hcard (7 / 8) := hball_sub hz
  have hdenz : (evalSL2 D A hcard γ.1).denom z ≠ 0 := (hchi γ.1 z hz_ext).1
  have hdenw : (evalSL2 D A hcard γ.1).denom w ≠ 0 := (hchi γ.1 w hw).1
  have hzz : z ≠ (evalSL2 D A hcard γ.1).act z :=
    sub_act_ne_zero_on_extDomainScaled hsep γ.2.1 hz_ext
  have hww : w ≠ (evalSL2 D A hcard γ.1).act w :=
    sub_act_ne_zero_on_extDomainScaled hsep γ.2.1 hw
  rw [omegaFactor_sub_one D A hcard hdenz hdenw hzz hww, norm_div, norm_neg, norm_mul, norm_mul,
    norm_mul, norm_pow]
  have hzw : ‖z - w‖ ≤ R := by
    have htri := dist_triangle z z₀ w
    rw [mem_ball] at hz
    simp only [dist_eq_norm] at htri hz
    linarith
  have hchi_prod : ‖(evalSL2 D A hcard γ.1).chi z‖ * ‖(evalSL2 D A hcard γ.1).chi w‖ ≤
      C₀ * ρ ^ γ.1.length := by
    have h1 := (hchi γ.1 z hz_ext).2
    have h2 := (hchi γ.1 w hw).2
    have hsq : (‖(evalSL2 D A hcard γ.1).chi z‖ * ‖(evalSL2 D A hcard γ.1).chi w‖) ^ 2 ≤
        (C₀ * ρ ^ γ.1.length) ^ 2 := by
      rw [mul_pow, sq (C₀ * ρ ^ γ.1.length)]
      exact mul_le_mul h1 h2 (sq_nonneg _) (mul_nonneg hC₀_pos.le (pow_nonneg hsep.rho_pos.le _))
    nlinarith [norm_nonneg ((evalSL2 D A hcard γ.1).chi z),
      norm_nonneg ((evalSL2 D A hcard γ.1).chi w),
      mul_nonneg hC₀_pos.le (pow_nonneg hsep.rho_pos.le γ.1.length)]
  have hnum_le : ‖z - w‖ ^ 2 * ‖(evalSL2 D A hcard γ.1).chi z‖ * ‖(evalSL2 D A hcard γ.1).chi w‖ ≤
      R ^ 2 * (C₀ * ρ ^ γ.1.length) := by
    rw [mul_assoc]
    exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hzw 2) hchi_prod
      (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (sq_nonneg R)
  have hden_ge : δ₁ * δ₂ ≤ ‖z - (evalSL2 D A hcard γ.1).act z‖ *
      ‖w - (evalSL2 D A hcard γ.1).act w‖ :=
    mul_le_mul (hdist₁ γ.1 γ.2.1 z hz) (hdist₂ γ.1 γ.2.1) hδ₂_pos.le (norm_nonneg _)
  calc
    ‖z - w‖ ^ 2 * ‖(evalSL2 D A hcard γ.1).chi z‖ * ‖(evalSL2 D A hcard γ.1).chi w‖ /
        (‖z - (evalSL2 D A hcard γ.1).act z‖ * ‖w - (evalSL2 D A hcard γ.1).act w‖)
        ≤ R ^ 2 * (C₀ * ρ ^ γ.1.length) / (δ₁ * δ₂) :=
          div_le_div₀ (mul_nonneg (sq_nonneg R) (mul_nonneg hC₀_pos.le (pow_nonneg hsep.rho_pos.le _))) hnum_le (mul_pos hδ₁_pos hδ₂_pos) hden_ge
    _ = M * ρ ^ γ.1.length := by simp only [M]; ring

lemma summable_omegaFactor_sub_one {n : ℕ} {D : DiskFamily n} {A : Finset (Fin n)}
    {hcard : 2 ≤ A.card} {ρ : ℝ} (hsep : IsSchottkySeparated D A hcard ρ)
    {z w : ℂ} (hz : z ∈ extDomainScaled D A hcard (7 / 8))
    (hw : w ∈ extDomainScaled D A hcard (7 / 8)) :
    Summable (fun γ : HalfSWord (A.card - 1) => ‖omegaFactor D A hcard z w γ.1 - 1‖) := by
  obtain ⟨δ, M, hδ_pos, hM_nn, _, hbd⟩ := exists_ball_omegaFactor_sub_one_le hsep hz hw
  exact (summable_halfSWord_geom hsep.rho_pos.le hsep.nat_coeff_mul_rho_lt_one hM_nn).of_nonneg_of_le
    (fun _ => norm_nonneg _) (fun γ => hbd γ z (mem_ball_self hδ_pos))

/-- Local uniform geometric majorant for `omegaInfFactor z γ - 1` on `ball z₀ δ`. -/
lemma exists_ball_omegaInfFactor_sub_one_le {n : ℕ} {D : DiskFamily n} {A : Finset (Fin n)}
    {hcard : 2 ≤ A.card} {ρ : ℝ} (hsep : IsSchottkySeparated D A hcard ρ)
    {z₀ : ℂ} (hz₀ : z₀ ∈ extDomainScaled D A hcard (7 / 8)) :
    ∃ (δ M : ℝ), 0 < δ ∧ 0 ≤ M ∧ ball z₀ δ ⊆ extDomainScaled D A hcard (7 / 8) ∧
      ∀ (γ : HalfSWord (A.card - 1)) (z : ℂ), z ∈ ball z₀ δ →
        ‖omegaInfFactor D A hcard z γ.1 - 1‖ ≤ M * ρ ^ γ.1.length := by
  obtain ⟨δ, hδ_pos, hball_sub, hdist⟩ := exists_ball_sub_act_dist_ge hsep hz₀
  obtain ⟨C_c, hCc_pos, _, hact_inf⟩ := exists_evalSL2_c_inv_and_act_sub_actInf_bound hsep
  let M : ℝ := C_c / δ
  refine ⟨δ, M, hδ_pos, by positivity, hball_sub, fun γ z hz => ?_⟩
  have hz_ext : z ∈ extDomainScaled D A hcard (7 / 8) := hball_sub hz
  have hzz : z ≠ (evalSL2 D A hcard γ.1).act z :=
    sub_act_ne_zero_on_extDomainScaled hsep γ.2.1 hz_ext
  rw [omegaInfFactor_sub_one D A hcard hzz, norm_div]
  calc
    ‖(evalSL2 D A hcard γ.1).act z - actInf (evalSL2 D A hcard γ.1)‖ /
        ‖z - (evalSL2 D A hcard γ.1).act z‖
        ≤ (C_c * ρ ^ γ.1.length) / δ :=
          div_le_div₀ (mul_nonneg hCc_pos.le (pow_nonneg hsep.rho_pos.le _)) (hact_inf γ.1 z γ.2.1 hz_ext) hδ_pos (hdist γ.1 γ.2.1 z hz)
    _ = M * ρ ^ γ.1.length := by simp only [M]; ring

lemma summable_omegaInfFactor_sub_one {n : ℕ} {D : DiskFamily n} {A : Finset (Fin n)}
    {hcard : 2 ≤ A.card} {ρ : ℝ} (hsep : IsSchottkySeparated D A hcard ρ)
    {z : ℂ} (hz : z ∈ extDomainScaled D A hcard (7 / 8)) :
    Summable (fun γ : HalfSWord (A.card - 1) => ‖omegaInfFactor D A hcard z γ.1 - 1‖) := by
  obtain ⟨δ, M, hδ_pos, hM_nn, _, hbd⟩ := exists_ball_omegaInfFactor_sub_one_le hsep hz
  exact (summable_halfSWord_geom hsep.rho_pos.le hsep.nat_coeff_mul_rho_lt_one hM_nn).of_nonneg_of_le
    (fun _ => norm_nonneg _) (fun γ => hbd γ z (mem_ball_self hδ_pos))

/-- Holomorphicity of `z ↦ omegaProd D A hcard z w` on `extDomainScaled (7/8)`. -/
theorem omegaProd_diff {n : ℕ} {D : DiskFamily n} {A : Finset (Fin n)}
    {hcard : 2 ≤ A.card} {ρ : ℝ} (hsep : IsSchottkySeparated D A hcard ρ)
    {w : ℂ} (hw : w ∈ extDomainScaled D A hcard (7 / 8)) :
    DifferentiableOn ℂ (fun z : ℂ => omegaProd D A hcard z w) (extDomainScaled D A hcard (7 / 8)) := by
  refine differentiableOn_tprod (isOpen_extDomainScaled D A hcard (7 / 8)) ?_ ?_
  · intro γ z hz
    have hdenz : (evalSL2 D A hcard γ.1).denom z ≠ 0 :=
      evalSL2_denom_ne_zero_on_extDomainScaled hsep γ.1 hz
    have hact_diff : DifferentiableAt ℂ (fun u => (evalSL2 D A hcard γ.1).act u) z :=
      (MobiusSL2.hasDerivAt_act _ hdenz).differentiableAt
    have hnum : DifferentiableAt ℂ
        (fun u => (u - (evalSL2 D A hcard γ.1).act w) * (w - (evalSL2 D A hcard γ.1).act u)) z :=
      (differentiableAt_id.sub (differentiableAt_const _)).mul
        ((differentiableAt_const _).sub hact_diff)
    have hden : DifferentiableAt ℂ
        (fun u => (u - (evalSL2 D A hcard γ.1).act u) * (w - (evalSL2 D A hcard γ.1).act w)) z :=
      (differentiableAt_id.sub hact_diff).mul (differentiableAt_const _)
    have hden_ne : (z - (evalSL2 D A hcard γ.1).act z) * (w - (evalSL2 D A hcard γ.1).act w) ≠ 0 :=
      mul_ne_zero (sub_ne_zero.mpr (sub_act_ne_zero_on_extDomainScaled hsep γ.2.1 hz))
        (sub_ne_zero.mpr (sub_act_ne_zero_on_extDomainScaled hsep γ.2.1 hw))
    exact (hnum.div hden hden_ne).differentiableWithinAt
  · intro z₀ hz₀
    obtain ⟨δ, M, hδ_pos, hM_nn, _, hbd⟩ := exists_ball_omegaFactor_sub_one_le hsep hz₀ hw
    exact ⟨ball z₀ δ, ball_mem_nhds z₀ hδ_pos, fun γ => M * ρ ^ γ.1.length,
      summable_halfSWord_geom hsep.rho_pos.le hsep.nat_coeff_mul_rho_lt_one hM_nn, hbd⟩

/-- Holomorphicity of `z ↦ omega_sk D A hcard z w` on `extDomainScaled (7/8)`. -/
theorem omega_sk_diff {n : ℕ} {D : DiskFamily n} {A : Finset (Fin n)}
    {hcard : 2 ≤ A.card} {ρ : ℝ} (hsep : IsSchottkySeparated D A hcard ρ)
    {w : ℂ} (hw : w ∈ extDomainScaled D A hcard (7 / 8)) :
    DifferentiableOn ℂ (fun z : ℂ => omega_sk D A hcard z w) (extDomainScaled D A hcard (7 / 8)) :=
  (differentiableOn_id.sub (differentiableOn_const w)).mul (omegaProd_diff hsep hw)

/-- Holomorphicity of `omega_inf_sk D A hcard` on `extDomainScaled (7/8)`. -/
theorem omega_inf_sk_diff {n : ℕ} {D : DiskFamily n} {A : Finset (Fin n)}
    {hcard : 2 ≤ A.card} {ρ : ℝ} (hsep : IsSchottkySeparated D A hcard ρ) :
    DifferentiableOn ℂ (omega_inf_sk D A hcard) (extDomainScaled D A hcard (7 / 8)) := by
  refine differentiableOn_tprod (isOpen_extDomainScaled D A hcard (7 / 8)) ?_ ?_
  · intro γ z hz
    have hdenz : (evalSL2 D A hcard γ.1).denom z ≠ 0 :=
      evalSL2_denom_ne_zero_on_extDomainScaled hsep γ.1 hz
    have hact_diff : DifferentiableAt ℂ (fun u => (evalSL2 D A hcard γ.1).act u) z :=
      (MobiusSL2.hasDerivAt_act _ hdenz).differentiableAt
    have hnum : DifferentiableAt ℂ (fun u => u - actInf (evalSL2 D A hcard γ.1)) z :=
      differentiableAt_id.sub (differentiableAt_const _)
    have hden : DifferentiableAt ℂ (fun u => u - (evalSL2 D A hcard γ.1).act u) z :=
      differentiableAt_id.sub hact_diff
    have hden_ne : z - (evalSL2 D A hcard γ.1).act z ≠ 0 :=
      sub_ne_zero.mpr (sub_act_ne_zero_on_extDomainScaled hsep γ.2.1 hz)
    exact (hnum.div hden hden_ne).differentiableWithinAt
  · intro z₀ hz₀
    obtain ⟨δ, M, hδ_pos, hM_nn, _, hbd⟩ := exists_ball_omegaInfFactor_sub_one_le hsep hz₀
    exact ⟨ball z₀ δ, ball_mem_nhds z₀ hδ_pos, fun γ => M * ρ ^ γ.1.length,
      summable_halfSWord_geom hsep.rho_pos.le hsep.nat_coeff_mul_rho_lt_one hM_nn, hbd⟩

/-- Exact skew-symmetry `ω(w, z) = -ω(z, w)`. -/
theorem omega_sk_skew {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) (hcard : 2 ≤ A.card)
    (z w : ℂ) :
    omega_sk D A hcard w z = -omega_sk D A hcard z w := by
  have hprod : omegaProd D A hcard w z = omegaProd D A hcard z w := by
    simp only [omegaProd]
    congr 1; funext γ
    exact omegaFactor_symm D A hcard z w γ.1
  simp only [omega_sk, hprod]
  ring

lemma omegaProd_diag {n : ℕ} {D : DiskFamily n} {A : Finset (Fin n)}
    {hcard : 2 ≤ A.card} {ρ : ℝ} (hsep : IsSchottkySeparated D A hcard ρ)
    {w : ℂ} (hw : w ∈ extDomainScaled D A hcard (7 / 8)) :
    omegaProd D A hcard w w = 1 := by
  have h1 : (fun γ : HalfSWord (A.card - 1) => omegaFactor D A hcard w w γ.1) = fun _ => 1 := by
    funext γ
    exact omegaFactor_diag D A hcard (sub_act_ne_zero_on_extDomainScaled hsep γ.2.1 hw)
  simp only [omegaProd, h1, tprod_one]

/-- Unit diagonal derivative `∂_z ω(z, w)|_{z = w} = 1`. -/
theorem omega_sk_hasDerivAt_diag {n : ℕ} {D : DiskFamily n} {A : Finset (Fin n)}
    {hcard : 2 ≤ A.card} {ρ : ℝ} (hsep : IsSchottkySeparated D A hcard ρ)
    {w : ℂ} (hw : w ∈ extDomainScaled D A hcard (7 / 8)) :
    HasDerivAt (fun z : ℂ => omega_sk D A hcard z w) 1 w := by
  have hsub : HasDerivAt (fun z : ℂ => z - w) 1 w := (hasDerivAt_id' w).sub_const w
  have hprod_diff : DifferentiableAt ℂ (fun z : ℂ => omegaProd D A hcard z w) w :=
    (omegaProd_diff hsep hw).differentiableAt
      ((isOpen_extDomainScaled D A hcard (7 / 8)).mem_nhds hw)
  have hmul := hsub.fun_mul hprod_diff.hasDerivAt
  simpa only [omega_sk, sub_self, zero_mul, add_zero, one_mul, omegaProd_diag hsep hw] using hmul


/-- Nonvanishing of `omega_sk z w` for `z, w ∈ extDomainScaled (7/8)` in distinct `Γ`-orbits. -/
theorem omega_sk_ne_zero {n : ℕ} {D : DiskFamily n} {A : Finset (Fin n)}
    {hcard : 2 ≤ A.card} {ρ : ℝ} (hsep : IsSchottkySeparated D A hcard ρ)
    {z w : ℂ} (hz : z ∈ extDomainScaled D A hcard (7 / 8))
    (hw : w ∈ extDomainScaled D A hcard (7 / 8))
    (hzw : z ≠ w)
    (horbit : ∀ γ : SWord (A.card - 1), γ ≠ 1 → z ≠ (evalSL2 D A hcard γ).act w) :
    omega_sk D A hcard z w ≠ 0 := by
  refine mul_ne_zero (sub_ne_zero.mpr hzw) ?_
  refine tprod_ne_zero_of_summable_sub_one (summable_omegaFactor_sub_one hsep hz hw) fun γ => ?_
  have h1 : z - (evalSL2 D A hcard γ.1).act w ≠ 0 := sub_ne_zero.mpr (horbit γ.1 γ.2.1)
  have h2 : w - (evalSL2 D A hcard γ.1).act z ≠ 0 := by
    apply sub_ne_zero.mpr
    intro heq
    apply horbit γ.1⁻¹ (inv_ne_one.mpr γ.2.1)
    have hdenz : (evalSL2 D A hcard γ.1).denom z ≠ 0 :=
      evalSL2_denom_ne_zero_on_extDomainScaled hsep γ.1 hz
    rw [evalSL2_inv, heq, MobiusSL2.act_inv _ hdenz]
  have h3 : z - (evalSL2 D A hcard γ.1).act z ≠ 0 :=
    sub_ne_zero.mpr (sub_act_ne_zero_on_extDomainScaled hsep γ.2.1 hz)
  have h4 : w - (evalSL2 D A hcard γ.1).act w ≠ 0 :=
    sub_ne_zero.mpr (sub_act_ne_zero_on_extDomainScaled hsep γ.2.1 hw)
  exact div_ne_zero (mul_ne_zero h1 h2) (mul_ne_zero h3 h4)

/-- Nonvanishing of `omega_sk z w` directly matching `SchottkyFayData.homega_ne_zero`: for any
`1 < lam ≤ 16 / 15`, any interior point `w`, and any `z ∈ doubleScaledDomain lam` with `z ≠ w`. -/
theorem omega_sk_ne_zero_of_isInteriorAtScale {n : ℕ} {D : DiskFamily n} {A : Finset (Fin n)}
    {hcard : 2 ≤ A.card} {ρ : ℝ} (hsep : IsSchottkySeparated D A hcard ρ)
    {lam : ℝ} (hlam1 : 1 < lam) (hlam_le : lam ≤ 16 / 15)
    {w z : ℂ} (hw : IsInteriorAtScale D A hcard lam w)
    (hz : z ∈ doubleScaledDomain D A hcard lam) (hzw : z ≠ w) :
    omega_sk D A hcard z w ≠ 0 :=
  omega_sk_ne_zero hsep
    (doubleScaledDomain_subset_extDomainScaled hsep hlam1 hlam_le hz)
    (doubleScaledDomain_subset_extDomainScaled hsep hlam1 hlam_le (hw.mem_doubleScaledDomain hlam1))
    hzw
    (fun _ hγ => ne_evalSL2_act_of_isInteriorAtScale hsep hlam1 hlam_le hw hz hγ)

/-- Nonvanishing of `omega_inf_sk z` everywhere on `extDomainScaled (7/8)`. -/
theorem omega_inf_sk_ne_zero {n : ℕ} {D : DiskFamily n} {A : Finset (Fin n)}
    {hcard : 2 ≤ A.card} {ρ : ℝ} (hsep : IsSchottkySeparated D A hcard ρ)
    {z : ℂ} (hz : z ∈ extDomainScaled D A hcard (7 / 8)) :
    omega_inf_sk D A hcard z ≠ 0 := by
  refine tprod_ne_zero_of_summable_sub_one (summable_omegaInfFactor_sub_one hsep hz) fun γ => ?_
  have hnil : γ.1.1 ≠ [] := fun h => γ.2.1 ((SWord.eq_one_iff_val_nil γ.1).mpr h)
  obtain ⟨s₁, hhead⟩ := Option.ne_none_iff_exists'.mp (List.head?_eq_none_iff.not.mpr hnil)
  have hmem34 := actInf_evalSL2_mem_scaled_disk hsep hhead
  have hnum : z - actInf (evalSL2 D A hcard γ.1) ≠ 0 := by
    apply sub_ne_zero.mpr
    intro heq
    apply hz
    refine mem_iUnion.mpr ⟨s₁, ?_⟩
    rw [heq]
    exact closedBall_subset_closedBall (by nlinarith [schottkyRadius_pos D A hcard s₁]) hmem34
  have hden : z - (evalSL2 D A hcard γ.1).act z ≠ 0 :=
    sub_ne_zero.mpr (sub_act_ne_zero_on_extDomainScaled hsep γ.2.1 hz)
  exact div_ne_zero hnum hden

/-- Helper: `c / z → 0` as `z → ∞` along `cocompact ℂ`. -/
private lemma tendsto_const_div_cocompact (c : ℂ) :
    Tendsto (fun z : ℂ => c / z) (cocompact ℂ) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [tendsto_norm_cocompact_atTop.eventually
    (eventually_gt_atTop (‖c‖ / ε + 1))] with z hz
  rw [dist_zero_right, norm_div]
  have hz_pos : 0 < ‖z‖ := by
    have hnn : 0 ≤ ‖c‖ / ε := div_nonneg (norm_nonneg c) hε.le
    linarith
  rw [div_lt_iff₀ hz_pos]
  have h1 : ‖c‖ < ε * ‖z‖ := by
    have : ‖c‖ / ε < ‖z‖ := by linarith
    exact (div_lt_iff₀' hε).mp this
  linarith

/-- Helper: `f z / z → 0` when `f z → L` along `cocompact ℂ`. -/
private lemma tendsto_div_id_cocompact_of_tendsto {f : ℂ → ℂ} {L : ℂ}
    (hf : Tendsto f (cocompact ℂ) (𝓝 L)) :
    Tendsto (fun z : ℂ => f z / z) (cocompact ℂ) (𝓝 0) := by
  have hinv : Tendsto (fun z : ℂ => (1 : ℂ) / z) (cocompact ℂ) (𝓝 0) :=
    tendsto_const_div_cocompact 1
  have hmul := hf.mul hinv
  rw [mul_zero] at hmul
  exact hmul.congr fun z => by ring

/-- Exact infinity asymptotic `ω(z, w) / z → ω_∞(w)` as `z → ∞`. -/
theorem omega_sk_asymptotic {n : ℕ} {D : DiskFamily n} {A : Finset (Fin n)}
    {hcard : 2 ≤ A.card} {ρ : ℝ} (hsep : IsSchottkySeparated D A hcard ρ)
    {w : ℂ} (hw : w ∈ extDomainScaled D A hcard (7 / 8)) :
    Tendsto (fun z : ℂ => omega_sk D A hcard z w / z) (cocompact ℂ)
      (𝓝 (omega_inf_sk D A hcard w)) := by
  obtain ⟨M_disk, hM_pos, hdisk⟩ := exists_schottkyDisks_bound D A hcard
  obtain ⟨C₀, hC₀_pos, hchi⟩ := norm_chi_sq_evalSL2_le_on_extDomainScaled hsep
  obtain ⟨C_c, hCc_pos, hc_inv_sq, _⟩ := exists_evalSL2_c_inv_and_act_sub_actInf_bound hsep
  obtain ⟨δ_w, hδw_pos, hdist_w⟩ := exists_dist_sub_act_ge hsep hw
  have hlin : Tendsto (fun z : ℂ => (z - w) / z) (cocompact ℂ) (𝓝 1) := by
    have h1 : Tendsto (fun z : ℂ => (1 : ℂ) - w / z) (cocompact ℂ) (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub (tendsto_const_div_cocompact w)
    rw [sub_zero] at h1
    refine h1.congr' ?_
    filter_upwards [tendsto_norm_cocompact_atTop.eventually (eventually_gt_atTop (1 : ℝ))] with z hz
    have hz0 : z ≠ 0 := norm_ne_zero_iff.mp (by linarith)
    field_simp [hz0]
  have hprod : Tendsto (fun z : ℂ => omegaProd D A hcard z w) (cocompact ℂ)
      (𝓝 (omega_inf_sk D A hcard w)) := by
    let M_const : ℝ := 16 * Real.sqrt (C_c * C₀) / δ_w
    have hM_nn : 0 ≤ M_const := by positivity
    refine tendsto_tprod_of_dominated
      (summable_halfSWord_geom hsep.rho_pos.le hsep.nat_coeff_mul_rho_lt_one hM_nn) ?_ ?_
    · filter_upwards [tendsto_norm_cocompact_atTop.eventually
        (eventually_ge_atTop (2 * M_disk + 2 * ‖w‖ + 2))] with z hz γ
      have hz_pos : 0 < ‖z‖ := by
        have : 0 ≤ ‖w‖ := norm_nonneg w
        linarith
      have hz_extDomain : z ∈ extDomain D A hcard := by
        intro hmem
        simp only [mem_iUnion] at hmem
        rcases hmem with ⟨s, hs⟩
        have hle := hdisk s z hs
        have : 0 ≤ ‖w‖ := norm_nonneg w
        linarith
      have hz_ext : z ∈ extDomainScaled D A hcard (7 / 8) :=
        extDomain_subset_extDomainScaled D A hcard (by norm_num) hz_extDomain
      have hdenz : (evalSL2 D A hcard γ.1).denom z ≠ 0 := (hchi γ.1 z hz_ext).1
      have hdenw : (evalSL2 D A hcard γ.1).denom w ≠ 0 := (hchi γ.1 w hw).1
      have hzz : z ≠ (evalSL2 D A hcard γ.1).act z :=
        sub_act_ne_zero_on_extDomainScaled hsep γ.2.1 hz_ext
      have hww : w ≠ (evalSL2 D A hcard γ.1).act w :=
        sub_act_ne_zero_on_extDomainScaled hsep γ.2.1 hw
      rw [omegaFactor_sub_one D A hcard hdenz hdenw hzz hww, norm_div, norm_neg, norm_mul, norm_mul,
        norm_mul, norm_pow]
      set G := evalSL2 D A hcard γ.1
      have hc_ne : G.c ≠ 0 := evalSL2_c_ne_zero D A hcard γ.2.1
      have hnil : γ.1.1 ≠ [] := fun h => γ.2.1 ((SWord.eq_one_iff_val_nil γ.1).mpr h)
      obtain ⟨s₁, hhead⟩ := Option.ne_none_iff_exists'.mp (List.head?_eq_none_iff.not.mpr hnil)
      obtain ⟨s_last, hlast⟩ := Option.ne_none_iff_exists'.mp (List.getLast?_eq_none_iff.not.mpr hnil)
      have hz_not_last : z ∉ schottkyDisk D A hcard s_last.inv := fun hm =>
        hz_extDomain (mem_iUnion.mpr ⟨s_last.inv, hm⟩)
      have hGz_le : ‖G.act z‖ ≤ M_disk :=
        hdisk s₁ _ (ball_subset_closedBall (evalSL2_ping_pong D A hcard hhead hlast hz_not_last).2)
      have hinv_ne : γ.1⁻¹ ≠ 1 := inv_ne_one.mpr γ.2.1
      have hnil_inv : γ.1⁻¹.1 ≠ [] := fun h => hinv_ne ((SWord.eq_one_iff_val_nil γ.1⁻¹).mpr h)
      obtain ⟨s_inv, hhead_inv⟩ := Option.ne_none_iff_exists'.mp
        (List.head?_eq_none_iff.not.mpr hnil_inv)
      have hactInf_inv_le : ‖actInf G⁻¹‖ ≤ M_disk := by
        have hMinv : G⁻¹ = evalSL2 D A hcard γ.1⁻¹ := (evalSL2_inv D A hcard γ.1).symm
        rw [hMinv]
        exact hdisk s_inv _ (ball_subset_closedBall (actInf_evalSL2_mem_schottkyBall D A hcard hhead_inv))
      have hzw_le : ‖z - w‖ ≤ 2 * ‖z‖ := by
        have htri := norm_sub_le z w
        linarith
      have hzz_ge : ‖z‖ / 2 ≤ ‖z - G.act z‖ := by
        have htri := norm_sub_norm_le z (G.act z)
        have : 0 ≤ ‖w‖ := norm_nonneg w
        linarith
      have hz_pole_ge : ‖z‖ / 2 ≤ ‖z - actInf G⁻¹‖ := by
        have htri := norm_sub_norm_le z (actInf G⁻¹)
        have : 0 ≤ ‖w‖ := norm_nonneg w
        linarith
      have hchiz_le : ‖G.chi z‖ ≤ 2 * ‖G.c‖⁻¹ / ‖z‖ := by
        change ‖(G.denom z)⁻¹‖ ≤ _
        rw [denom_eq_c_mul_sub_actInf_inv G hc_ne z, norm_inv, norm_mul, mul_inv]
        have h1 : ‖z - actInf G⁻¹‖⁻¹ ≤ (‖z‖ / 2)⁻¹ :=
          inv_anti₀ (half_pos hz_pos) hz_pole_ge
        calc
          ‖G.c‖⁻¹ * ‖z - actInf G⁻¹‖⁻¹
              ≤ ‖G.c‖⁻¹ * (‖z‖ / 2)⁻¹ := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr (norm_nonneg _))
          _ = 2 * ‖G.c‖⁻¹ / ‖z‖ := by field_simp [hz_pos.ne']
      have hcw_prod : ‖G.c‖⁻¹ * ‖G.chi w‖ ≤ Real.sqrt (C_c * C₀) * ρ ^ γ.1.length := by
        have h1 := hc_inv_sq γ.1 γ.2.1
        have h2 := (hchi γ.1 w hw).2
        have hsq : (‖G.c‖⁻¹ * ‖G.chi w‖) ^ 2 ≤ (Real.sqrt (C_c * C₀) * ρ ^ γ.1.length) ^ 2 := by
          rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), sq (ρ ^ γ.1.length)]
          have hmul := mul_le_mul h1 h2 (sq_nonneg _)
            (mul_nonneg hCc_pos.le (pow_nonneg hsep.rho_pos.le _))
          linarith
        nlinarith [inv_nonneg.mpr (norm_nonneg G.c), norm_nonneg (G.chi w),
          mul_nonneg (Real.sqrt_nonneg (C_c * C₀)) (pow_nonneg hsep.rho_pos.le γ.1.length)]
      have hnum_le : ‖z - w‖ ^ 2 * ‖G.chi z‖ * ‖G.chi w‖ ≤
          (4 * ‖z‖ ^ 2) * (2 * ‖G.c‖⁻¹ / ‖z‖) * ‖G.chi w‖ := by
        have hzw2 : ‖z - w‖ ^ 2 ≤ 4 * ‖z‖ ^ 2 := by
          have := pow_le_pow_left₀ (norm_nonneg _) hzw_le 2
          linarith
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul hzw2 hchiz_le (norm_nonneg _) (by positivity)) (norm_nonneg _)
      have hnum_simp : (4 * ‖z‖ ^ 2) * (2 * ‖G.c‖⁻¹ / ‖z‖) * ‖G.chi w‖ =
          8 * ‖z‖ * (‖G.c‖⁻¹ * ‖G.chi w‖) := by
        field_simp [hz_pos.ne']; ring
      have hden_ge : (‖z‖ / 2) * δ_w ≤ ‖z - G.act z‖ * ‖w - G.act w‖ :=
        mul_le_mul hzz_ge (hdist_w γ.1 γ.2.1) hδw_pos.le (norm_nonneg _)
      calc
        ‖z - w‖ ^ 2 * ‖G.chi z‖ * ‖G.chi w‖ / (‖z - G.act z‖ * ‖w - G.act w‖)
            ≤ (8 * ‖z‖ * (Real.sqrt (C_c * C₀) * ρ ^ γ.1.length)) / ((‖z‖ / 2) * δ_w) := by
              refine div_le_div₀ (mul_nonneg (by positivity) (mul_nonneg (Real.sqrt_nonneg _) (pow_nonneg hsep.rho_pos.le _))) ?_ (mul_pos (half_pos hz_pos) hδw_pos) hden_ge
              calc
                ‖z - w‖ ^ 2 * ‖G.chi z‖ * ‖G.chi w‖
                    ≤ 8 * ‖z‖ * (‖G.c‖⁻¹ * ‖G.chi w‖) := by linarith [hnum_le, hnum_simp]
                _ ≤ 8 * ‖z‖ * (Real.sqrt (C_c * C₀) * ρ ^ γ.1.length) :=
                    mul_le_mul_of_nonneg_left hcw_prod (by positivity)
        _ = M_const * ρ ^ γ.1.length := by
            simp only [M_const]
            field_simp [hz_pos.ne', hδw_pos.ne']
            ring
    · intro γ
      have hww : w - (evalSL2 D A hcard γ.1).act w ≠ 0 :=
        sub_ne_zero.mpr (sub_act_ne_zero_on_extDomainScaled hsep γ.2.1 hw)
      have hGz : Tendsto (fun z : ℂ => (evalSL2 D A hcard γ.1).act z) (cocompact ℂ)
          (𝓝 (actInf (evalSL2 D A hcard γ.1))) :=
        tendsto_evalSL2_act_cocompact D A hcard γ.2.1
      have hratio1 : Tendsto
          (fun z : ℂ => (z - (evalSL2 D A hcard γ.1).act w) / (z - (evalSL2 D A hcard γ.1).act z))
          (cocompact ℂ) (𝓝 1) := by
        have htop : Tendsto (fun z : ℂ => (1 : ℂ) - (evalSL2 D A hcard γ.1).act w / z)
            (cocompact ℂ) (𝓝 1) := by
          simpa using tendsto_const_nhds.sub (tendsto_const_div_cocompact ((evalSL2 D A hcard γ.1).act w))
        have hbot : Tendsto (fun z : ℂ => (1 : ℂ) - (evalSL2 D A hcard γ.1).act z / z)
            (cocompact ℂ) (𝓝 1) := by
          simpa using tendsto_const_nhds.sub (tendsto_div_id_cocompact_of_tendsto hGz)
        have hdiv : Tendsto
            (fun z : ℂ => (1 - (evalSL2 D A hcard γ.1).act w / z) /
              (1 - (evalSL2 D A hcard γ.1).act z / z))
            (cocompact ℂ) (𝓝 1) := by
          have h := htop.div hbot one_ne_zero
          rw [div_one] at h
          exact h
        refine hdiv.congr' ?_
        filter_upwards [tendsto_norm_cocompact_atTop.eventually (eventually_gt_atTop (1 : ℝ))] with z hz
        have hz0 : z ≠ 0 := norm_ne_zero_iff.mp (by linarith)
        rw [show 1 - (evalSL2 D A hcard γ.1).act w / z =
              (z - (evalSL2 D A hcard γ.1).act w) / z by field_simp [hz0],
            show 1 - (evalSL2 D A hcard γ.1).act z / z =
              (z - (evalSL2 D A hcard γ.1).act z) / z by field_simp [hz0],
            div_div_div_cancel_right₀ hz0]
      have hratio2 : Tendsto
          (fun z : ℂ => (w - (evalSL2 D A hcard γ.1).act z) / (w - (evalSL2 D A hcard γ.1).act w))
          (cocompact ℂ) (𝓝 (omegaInfFactor D A hcard w γ.1)) :=
        ((tendsto_const_nhds.sub hGz).div_const _)
      have hmul := hratio1.mul hratio2
      rw [one_mul] at hmul
      exact hmul.congr fun z => by simp only [omegaFactor, div_mul_div_comm]
  have hfull := hlin.mul hprod
  rw [one_mul] at hfull
  exact hfull.congr fun z => by simp only [omega_sk]; ring

/-- Exact infinity decay `‖ω_∞(z) - 1‖ ≤ C / ‖z‖` for large `‖z‖`. -/
theorem omega_inf_sk_asymptotic {n : ℕ} {D : DiskFamily n} {A : Finset (Fin n)}
    {hcard : 2 ≤ A.card} {ρ : ℝ} (hsep : IsSchottkySeparated D A hcard ρ) :
    ∃ C R : ℝ, ∀ z : ℂ, R ≤ ‖z‖ → ‖omega_inf_sk D A hcard z - 1‖ ≤ C / ‖z‖ := by
  obtain ⟨M_disk, hM_pos, hdisk⟩ := exists_schottkyDisks_bound D A hcard
  obtain ⟨C_c, hCc_pos, hc_inv_sq, _⟩ := exists_evalSL2_c_inv_and_act_sub_actInf_bound hsep
  have hsum_ρ : Summable (fun γ : HalfSWord (A.card - 1) => ρ ^ γ.1.length) := by
    simpa using summable_halfSWord_geom hsep.rho_pos.le hsep.nat_coeff_mul_rho_lt_one (M := 1) zero_le_one
  let S_ρ : ℝ := ∑' γ : HalfSWord (A.card - 1), ρ ^ γ.1.length
  have hS_nn : 0 ≤ S_ρ := tsum_nonneg fun _ => pow_nonneg hsep.rho_pos.le _
  let K_c : ℝ := 4 * C_c * S_ρ
  have hKc_nn : 0 ≤ K_c := by positivity
  let R : ℝ := max (2 * M_disk + 2) (2 * K_c + 1)
  refine ⟨4 * K_c, R, fun z hz => ?_⟩
  have hz_big : 2 * M_disk + 2 ≤ ‖z‖ := le_trans (le_max_left _ _) hz
  have hz_K : 2 * K_c + 1 ≤ ‖z‖ := le_trans (le_max_right _ _) hz
  have hz_ge1 : 1 ≤ ‖z‖ := by linarith
  have hz_pos : 0 < ‖z‖ := by linarith
  have hz_extDomain : z ∈ extDomain D A hcard := by
    intro hmem
    simp only [mem_iUnion] at hmem
    rcases hmem with ⟨s, hs⟩
    linarith [hdisk s z hs]
  have hz_ext : z ∈ extDomainScaled D A hcard (7 / 8) :=
    extDomain_subset_extDomainScaled D A hcard (by norm_num) hz_extDomain
  have hterm_le : ∀ γ : HalfSWord (A.card - 1),
      ‖omegaInfFactor D A hcard z γ.1 - 1‖ ≤ (4 * C_c / ‖z‖) * ρ ^ γ.1.length := by
    intro γ
    set G := evalSL2 D A hcard γ.1
    have hc_ne : G.c ≠ 0 := evalSL2_c_ne_zero D A hcard γ.2.1
    have hdenz : G.denom z ≠ 0 := evalSL2_denom_ne_zero_on_extDomainScaled hsep γ.1 hz_ext
    have hzz : z ≠ G.act z := sub_act_ne_zero_on_extDomainScaled hsep γ.2.1 hz_ext
    have hnil : γ.1.1 ≠ [] := fun h => γ.2.1 ((SWord.eq_one_iff_val_nil γ.1).mpr h)
    obtain ⟨s₁, hhead⟩ := Option.ne_none_iff_exists'.mp (List.head?_eq_none_iff.not.mpr hnil)
    obtain ⟨s_last, hlast⟩ := Option.ne_none_iff_exists'.mp (List.getLast?_eq_none_iff.not.mpr hnil)
    have hz_not_last : z ∉ schottkyDisk D A hcard s_last.inv := fun hm =>
      hz_extDomain (mem_iUnion.mpr ⟨s_last.inv, hm⟩)
    have hGz_le : ‖G.act z‖ ≤ M_disk :=
      hdisk s₁ _ (ball_subset_closedBall (evalSL2_ping_pong D A hcard hhead hlast hz_not_last).2)
    have hinv_ne : γ.1⁻¹ ≠ 1 := inv_ne_one.mpr γ.2.1
    have hnil_inv : γ.1⁻¹.1 ≠ [] := fun h => hinv_ne ((SWord.eq_one_iff_val_nil γ.1⁻¹).mpr h)
    obtain ⟨s_inv, hhead_inv⟩ := Option.ne_none_iff_exists'.mp
      (List.head?_eq_none_iff.not.mpr hnil_inv)
    have hactInf_inv_le : ‖actInf G⁻¹‖ ≤ M_disk := by
      have hMinv : G⁻¹ = evalSL2 D A hcard γ.1⁻¹ := (evalSL2_inv D A hcard γ.1).symm
      rw [hMinv]
      exact hdisk s_inv _ (ball_subset_closedBall (actInf_evalSL2_mem_schottkyBall D A hcard hhead_inv))
    have hzz_ge : ‖z‖ / 2 ≤ ‖z - G.act z‖ := by linarith [norm_sub_norm_le z (G.act z)]
    have hz_pole_ge : ‖z‖ / 2 ≤ ‖z - actInf G⁻¹‖ := by linarith [norm_sub_norm_le z (actInf G⁻¹)]
    rw [omegaInfFactor_sub_one D A hcard hzz, act_sub_actInf G hc_ne hdenz, norm_div, norm_div,
      norm_neg]
    have hchiz_eq : ‖G.chi z‖ = ‖G.c‖⁻¹ * ‖z - actInf G⁻¹‖⁻¹ := by
      change ‖(G.denom z)⁻¹‖ = _
      rw [denom_eq_c_mul_sub_actInf_inv G hc_ne z, norm_inv, norm_mul, mul_inv]
    rw [hchiz_eq]
    have hinv_z : ‖z - actInf G⁻¹‖⁻¹ ≤ 2 / ‖z‖ := by
      have h1 := inv_anti₀ (half_pos hz_pos) hz_pole_ge
      rwa [inv_div] at h1
    have hinv_zz : ‖z - G.act z‖⁻¹ ≤ 2 / ‖z‖ := by
      have h1 := inv_anti₀ (half_pos hz_pos) hzz_ge
      rwa [inv_div] at h1
    have hc2 := hc_inv_sq γ.1 γ.2.1
    have hsq_le : (2 / ‖z‖) * (2 / ‖z‖) ≤ 4 / ‖z‖ := by
      have h1 : 4 / ‖z‖ ^ 2 ≤ 4 / ‖z‖ :=
        div_le_div_of_nonneg_left (by norm_num) hz_pos (by nlinarith)
      linarith [show (2 / ‖z‖) * (2 / ‖z‖) = 4 / ‖z‖ ^ 2 by ring]
    calc
      ‖G.c‖⁻¹ * ‖z - actInf G⁻¹‖⁻¹ / ‖G.c‖ / ‖z - G.act z‖
          = (‖G.c‖⁻¹ ^ 2) * (‖z - actInf G⁻¹‖⁻¹ * ‖z - G.act z‖⁻¹) := by
            rw [div_eq_mul_inv, div_eq_mul_inv]; ring
      _ ≤ (C_c * ρ ^ γ.1.length) * ((2 / ‖z‖) * (2 / ‖z‖)) :=
            mul_le_mul hc2 (mul_le_mul hinv_z hinv_zz (inv_nonneg.mpr (norm_nonneg _)) (by positivity))
              (mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (inv_nonneg.mpr (norm_nonneg _)))
              (mul_nonneg hCc_pos.le (pow_nonneg hsep.rho_pos.le _))
      _ ≤ (C_c * ρ ^ γ.1.length) * (4 / ‖z‖) :=
            mul_le_mul_of_nonneg_left hsq_le (mul_nonneg hCc_pos.le (pow_nonneg hsep.rho_pos.le _))
      _ = (4 * C_c / ‖z‖) * ρ ^ γ.1.length := by ring
  have hsum_le : ∑' γ : HalfSWord (A.card - 1), ‖omegaInfFactor D A hcard z γ.1 - 1‖ ≤ K_c / ‖z‖ := by
    have h1 := Summable.tsum_le_tsum hterm_le (summable_omegaInfFactor_sub_one hsep hz_ext)
      (hsum_ρ.mul_left (4 * C_c / ‖z‖))
    rw [tsum_mul_left] at h1
    simpa only [K_c, S_ρ, div_mul_eq_mul_div] using h1
  have hhalf : K_c / ‖z‖ ≤ 1 / 2 := by
    rw [div_le_iff₀ hz_pos]
    linarith
  have hbound := norm_tprod_sub_one_le (summable_omegaInfFactor_sub_one hsep hz_ext) hsum_le hhalf
  simpa only [omega_inf_sk, mul_div_assoc'] using hbound


/-!
## Section 4: Burnside Exponential Product, Algebraic `Γ`-Transformation Law, and Negative-Trace Sign Pinning
-/

/-! ### Section 4A: `burnsideExpP`, Conjugation Invariance (Step A), and Cross-Ratio Miracle (Step B) -/

/-- The `γ`-th factor `(z - γ(repPt k)) / (z - γ(attPt k))` of the Burnside exponential product. -/
noncomputable def burnsideFactor {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n))
    (hcard : 2 ≤ A.card) (k : Fin (A.card - 1)) (z : ℂ)
    (γ : RightCosetRep (A.card - 1) k) : ℂ :=
  (z - (evalSL2 D A hcard γ.1).act (repPt D A hcard k)) /
    (z - (evalSL2 D A hcard γ.1).act (attPt D A hcard k))

/-- Burnside exponential product `P_k(z) = ∏'_{γ ∈ Γ/⟨θ_k⟩} (z - γ(repPt k)) / (z - γ(attPt k))`. -/
noncomputable def burnsideExpP {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n))
    (hcard : 2 ≤ A.card) (k : Fin (A.card - 1)) (z : ℂ) : ℂ :=
  ∏' γ : RightCosetRep (A.card - 1) k, burnsideFactor D A hcard k z γ

lemma burnsideFactor_sub_one {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n))
    (hcard : 2 ≤ A.card) (k : Fin (A.card - 1)) {z : ℂ}
    (γ : RightCosetRep (A.card - 1) k)
    (hne : z ≠ (evalSL2 D A hcard γ.1).act (attPt D A hcard k)) :
    burnsideFactor D A hcard k z γ - 1 =
      ((evalSL2 D A hcard γ.1).act (attPt D A hcard k) -
        (evalSL2 D A hcard γ.1).act (repPt D A hcard k)) /
        (z - (evalSL2 D A hcard γ.1).act (attPt D A hcard k)) := by
  simp only [burnsideFactor]
  rw [div_sub_one (sub_ne_zero.mpr hne)]
  congr 1; ring

lemma extDomainScaled_78_subset_34 {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n))
    (hcard : 2 ≤ A.card) :
    extDomainScaled D A hcard (7 / 8) ⊆ extDomainScaled D A hcard (3 / 4) := by
  intro z hz hmem
  apply hz
  simp only [mem_iUnion] at hmem ⊢
  rcases hmem with ⟨s, hs⟩
  exact ⟨s, closedBall_subset_closedBall (by nlinarith [schottkyRadius_pos D A hcard s]) hs⟩

lemma exists_ball_burnsideFactor_sub_one_le {n : ℕ} {D : DiskFamily n} {A : Finset (Fin n)}
    {hcard : 2 ≤ A.card} {ρ : ℝ} (hsep : IsSchottkySeparated D A hcard ρ)
    (k : Fin (A.card - 1)) {z₀ : ℂ} (hz₀ : z₀ ∈ extDomainScaled D A hcard (3 / 4)) :
    ∃ (δ M : ℝ), 0 < δ ∧ 0 ≤ M ∧ ball z₀ δ ⊆ extDomainScaled D A hcard (3 / 4) ∧
      ∀ (γ : RightCosetRep (A.card - 1) k) (z : ℂ), z ∈ ball z₀ δ →
        ‖burnsideFactor D A hcard k z γ - 1‖ ≤ M * ρ ^ γ.1.length := by
  obtain ⟨δ, hδ_pos, hball_sub, hdist⟩ := exists_ball_pole_dist_ge hsep hz₀
  obtain ⟨C_p, hCp_pos, hpole⟩ := norm_pole_diff_le hsep k
  refine ⟨δ, C_p / δ, hδ_pos, by positivity, hball_sub, fun γ z hz => ?_⟩
  have hz_ext := hball_sub hz
  have hne := (ne_poles_of_mem_extDomainScaled hsep k γ hz_ext).2
  rw [burnsideFactor_sub_one D A hcard k γ hne, norm_div, norm_sub_rev]
  calc
    ‖(evalSL2 D A hcard γ.1).act (repPt D A hcard k) -
        (evalSL2 D A hcard γ.1).act (attPt D A hcard k)‖ /
        ‖z - (evalSL2 D A hcard γ.1).act (attPt D A hcard k)‖
        ≤ (C_p * ρ ^ γ.1.length) / δ :=
          div_le_div₀ (mul_nonneg hCp_pos.le (pow_nonneg hsep.rho_pos.le _))
            (hpole γ) hδ_pos (hdist k γ z hz).2
    _ = (C_p / δ) * ρ ^ γ.1.length := by ring

lemma summable_burnsideFactor_sub_one {n : ℕ} {D : DiskFamily n} {A : Finset (Fin n)}
    {hcard : 2 ≤ A.card} {ρ : ℝ} (hsep : IsSchottkySeparated D A hcard ρ)
    (k : Fin (A.card - 1)) {z : ℂ} (hz : z ∈ extDomainScaled D A hcard (3 / 4)) :
    Summable (fun γ : RightCosetRep (A.card - 1) k => ‖burnsideFactor D A hcard k z γ - 1‖) := by
  obtain ⟨δ, M, hδ_pos, hM_nn, _, hbd⟩ := exists_ball_burnsideFactor_sub_one_le hsep k hz
  exact (summable_coset_geom hsep.rho_pos.le hsep.nat_coeff_mul_rho_lt_one k hM_nn).of_nonneg_of_le
    (fun _ => norm_nonneg _) (fun γ => hbd γ z (mem_ball_self hδ_pos))

theorem burnsideExpP_diff {n : ℕ} {D : DiskFamily n} {A : Finset (Fin n)}
    {hcard : 2 ≤ A.card} {ρ : ℝ} (hsep : IsSchottkySeparated D A hcard ρ)
    (k : Fin (A.card - 1)) :
    DifferentiableOn ℂ (burnsideExpP D A hcard k) (extDomainScaled D A hcard (3 / 4)) := by
  refine differentiableOn_tprod (isOpen_extDomainScaled D A hcard (3 / 4)) ?_ ?_
  · intro γ z hz
    have hne := (ne_poles_of_mem_extDomainScaled hsep k γ hz).2
    have hnum : DifferentiableAt ℂ
        (fun u : ℂ => u - (evalSL2 D A hcard γ.1).act (repPt D A hcard k)) z :=
      differentiableAt_id.sub (differentiableAt_const _)
    have hden : DifferentiableAt ℂ
        (fun u : ℂ => u - (evalSL2 D A hcard γ.1).act (attPt D A hcard k)) z :=
      differentiableAt_id.sub (differentiableAt_const _)
    exact (hnum.div hden (sub_ne_zero.mpr hne)).differentiableWithinAt
  · intro z₀ hz₀
    obtain ⟨δ, M, hδ_pos, hM_nn, _, hbd⟩ := exists_ball_burnsideFactor_sub_one_le hsep k hz₀
    exact ⟨ball z₀ δ, ball_mem_nhds z₀ hδ_pos, fun γ => M * ρ ^ γ.1.length,
      summable_coset_geom hsep.rho_pos.le hsep.nat_coeff_mul_rho_lt_one k hM_nn, hbd⟩

theorem burnsideExpP_ne_zero {n : ℕ} {D : DiskFamily n} {A : Finset (Fin n)}
    {hcard : 2 ≤ A.card} {ρ : ℝ} (hsep : IsSchottkySeparated D A hcard ρ)
    (k : Fin (A.card - 1)) {z : ℂ} (hz : z ∈ extDomainScaled D A hcard (3 / 4)) :
    burnsideExpP D A hcard k z ≠ 0 := by
  refine tprod_ne_zero_of_summable_sub_one (summable_burnsideFactor_sub_one hsep k hz) fun γ => ?_
  have hpoles := ne_poles_of_mem_extDomainScaled hsep k γ hz
  exact div_ne_zero (sub_ne_zero.mpr hpoles.1) (sub_ne_zero.mpr hpoles.2)

theorem tendsto_burnsideExpP_cocompact {n : ℕ} {D : DiskFamily n} {A : Finset (Fin n)}
    {hcard : 2 ≤ A.card} {ρ : ℝ} (hsep : IsSchottkySeparated D A hcard ρ)
    (k : Fin (A.card - 1)) :
    Tendsto (burnsideExpP D A hcard k) (cocompact ℂ) (𝓝 1) := by
  obtain ⟨M_disk, hM_pos, hdisk⟩ := exists_schottkyDisks_bound D A hcard
  obtain ⟨C_p, hCp_pos, hpole⟩ := norm_pole_diff_le hsep k
  have h1 : (1 : ℂ) = ∏' _ : RightCosetRep (A.card - 1) k, (1 : ℂ) := tprod_one.symm
  rw [h1]
  refine tendsto_tprod_of_dominated
    (summable_coset_geom hsep.rho_pos.le hsep.nat_coeff_mul_rho_lt_one k hCp_pos.le) ?_ ?_
  · filter_upwards [tendsto_norm_cocompact_atTop.eventually
      (eventually_ge_atTop (2 * M_disk + 2))] with z hz γ
    have hp := poles_mem_scaled_union hsep k γ
    have hatt_le : ‖(evalSL2 D A hcard γ.1).act (attPt D A hcard k)‖ ≤ M_disk := by
      simp only [mem_iUnion] at hp
      rcases hp.2 with ⟨s, hs⟩
      exact hdisk s _ (closedBall_subset_closedBall (by nlinarith [schottkyRadius_pos D A hcard s]) hs)
    have hdist_ge : 1 ≤ ‖z - (evalSL2 D A hcard γ.1).act (attPt D A hcard k)‖ := by
      linarith [norm_sub_norm_le z ((evalSL2 D A hcard γ.1).act (attPt D A hcard k))]
    have hne : z ≠ (evalSL2 D A hcard γ.1).act (attPt D A hcard k) :=
      sub_ne_zero.mp (norm_pos_iff.mp (by linarith))
    rw [burnsideFactor_sub_one D A hcard k γ hne, norm_div, norm_sub_rev]
    calc
      ‖(evalSL2 D A hcard γ.1).act (repPt D A hcard k) -
          (evalSL2 D A hcard γ.1).act (attPt D A hcard k)‖ /
          ‖z - (evalSL2 D A hcard γ.1).act (attPt D A hcard k)‖
          ≤ (C_p * ρ ^ γ.1.length) / 1 :=
            div_le_div₀ (mul_nonneg hCp_pos.le (pow_nonneg hsep.rho_pos.le _))
              (hpole γ) one_pos hdist_ge
      _ = C_p * ρ ^ γ.1.length := div_one _
  · intro γ
    have htop : Tendsto
        (fun z : ℂ => (1 : ℂ) - (evalSL2 D A hcard γ.1).act (repPt D A hcard k) / z)
        (cocompact ℂ) (𝓝 1) := by
      simpa using tendsto_const_nhds.sub
        (tendsto_const_div_cocompact ((evalSL2 D A hcard γ.1).act (repPt D A hcard k)))
    have hbot : Tendsto
        (fun z : ℂ => (1 : ℂ) - (evalSL2 D A hcard γ.1).act (attPt D A hcard k) / z)
        (cocompact ℂ) (𝓝 1) := by
      simpa using tendsto_const_nhds.sub
        (tendsto_const_div_cocompact ((evalSL2 D A hcard γ.1).act (attPt D A hcard k)))
    have hdiv : Tendsto
        (fun z : ℂ => (1 - (evalSL2 D A hcard γ.1).act (repPt D A hcard k) / z) /
          (1 - (evalSL2 D A hcard γ.1).act (attPt D A hcard k) / z))
        (cocompact ℂ) (𝓝 1) := by
      have h := htop.div hbot one_ne_zero
      rw [div_one] at h
      exact h
    refine hdiv.congr' ?_
    filter_upwards [tendsto_norm_cocompact_atTop.eventually (eventually_gt_atTop (1 : ℝ))] with z hz
    have hz0 : z ≠ 0 := norm_ne_zero_iff.mp (by linarith)
    simp only [burnsideFactor]
    rw [show 1 - (evalSL2 D A hcard γ.1).act (repPt D A hcard k) / z =
          (z - (evalSL2 D A hcard γ.1).act (repPt D A hcard k)) / z by field_simp [hz0],
        show 1 - (evalSL2 D A hcard γ.1).act (attPt D A hcard k) / z =
          (z - (evalSL2 D A hcard γ.1).act (attPt D A hcard k)) / z by field_simp [hz0],
        div_div_div_cancel_right₀ hz0]

/-! ### Step A: Exact Conjugation Invariance `ω(η z, η w) = χ(η, z) χ(η, w) ω(z, w)` -/

theorem omega_sk_conj_invariance {n : ℕ} {D : DiskFamily n} {A : Finset (Fin n)}
    {hcard : 2 ≤ A.card} {ρ : ℝ} (hsep : IsSchottkySeparated D A hcard ρ)
    (η : SWord (A.card - 1)) {z w : ℂ}
    (hz : z ∈ extDomainScaled D A hcard (7 / 8))
    (hw : w ∈ extDomainScaled D A hcard (7 / 8))
    (hηz : (evalSL2 D A hcard η).act z ∈ extDomainScaled D A hcard (7 / 8))
    (hηw : (evalSL2 D A hcard η).act w ∈ extDomainScaled D A hcard (7 / 8)) :
    omega_sk D A hcard ((evalSL2 D A hcard η).act z) ((evalSL2 D A hcard η).act w) =
      (evalSL2 D A hcard η).chi z * (evalSL2 D A hcard η).chi w * omega_sk D A hcard z w := by
  have hprod : omegaProd D A hcard ((evalSL2 D A hcard η).act z) ((evalSL2 D A hcard η).act w) =
      omegaProd D A hcard z w := by
    simp only [omegaProd]
    have hfun : ∀ γ : HalfSWord (A.card - 1),
        omegaFactor D A hcard ((evalSL2 D A hcard η).act z) ((evalSL2 D A hcard η).act w) γ.1 =
          omegaFactor D A hcard z w (halfSWord_conj_equiv η γ).1 := by
      intro γ
      have hconj := omegaFactor_conj D A hcard
        (evalSL2_denom_ne_zero_on_extDomainScaled hsep η hz)
        (evalSL2_denom_ne_zero_on_extDomainScaled hsep η hw)
        (evalSL2_denom_ne_zero_on_extDomainScaled hsep γ.1 hηz)
        (evalSL2_denom_ne_zero_on_extDomainScaled hsep γ.1 hηw)
        (evalSL2_denom_ne_zero_on_extDomainScaled hsep (η⁻¹ * γ.1 * η) hz)
        (evalSL2_denom_ne_zero_on_extDomainScaled hsep (η⁻¹ * γ.1 * η) hw)
      rw [hconj]
      rcases halfSWord_conj_equiv_eq_or_inv η γ with heq | heq
      · rw [heq]
      · rw [heq]
        exact (omegaFactor_inv D A hcard
          (evalSL2_denom_ne_zero_on_extDomainScaled hsep (η⁻¹ * γ.1 * η) hz)
          (evalSL2_denom_ne_zero_on_extDomainScaled hsep (η⁻¹ * γ.1 * η) hw)
          (evalSL2_denom_ne_zero_on_extDomainScaled hsep (η⁻¹ * γ.1 * η)⁻¹ hz)
          (evalSL2_denom_ne_zero_on_extDomainScaled hsep (η⁻¹ * γ.1 * η)⁻¹ hw)).symm
    calc
      ∏' γ : HalfSWord (A.card - 1),
          omegaFactor D A hcard ((evalSL2 D A hcard η).act z) ((evalSL2 D A hcard η).act w) γ.1
          = ∏' γ : HalfSWord (A.card - 1),
              omegaFactor D A hcard z w (halfSWord_conj_equiv η γ).1 := by
            congr 1; funext γ; exact hfun γ
      _ = ∏' γ : HalfSWord (A.card - 1), omegaFactor D A hcard z w γ.1 :=
            tprod_reindex (halfSWord_conj_equiv η) (fun x => omegaFactor D A hcard z w x.1)
  simp only [omega_sk, hprod]
  rw [MobiusSL2.act_sub_act _
    (evalSL2_denom_ne_zero_on_extDomainScaled hsep η hz)
    (evalSL2_denom_ne_zero_on_extDomainScaled hsep η hw)]
  ring

/-! ### Step B: Cross-Ratio Miracle `(ω(z,w₁)ω(z₀,w₂))/(ω(z,w₂)ω(z₀,w₁)) = ∏'_γ CR(z,z₀; γw₁,γw₂)` -/

/-- Cross-ratio factor `((z - γ w₁)(z₀ - γ w₂)) / ((z - γ w₂)(z₀ - γ w₁))`. -/
noncomputable def crFactor {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) (hcard : 2 ≤ A.card)
    (z z₀ w₁ w₂ : ℂ) (γ : SWord (A.card - 1)) : ℂ :=
  ((z - (evalSL2 D A hcard γ).act w₁) * (z₀ - (evalSL2 D A hcard γ).act w₂)) /
    ((z - (evalSL2 D A hcard γ).act w₂) * (z₀ - (evalSL2 D A hcard γ).act w₁))

lemma crFactor_sub_one {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) (hcard : 2 ≤ A.card)
    {z z₀ w₁ w₂ : ℂ} {γ : SWord (A.card - 1)}
    (hw₁ : (evalSL2 D A hcard γ).denom w₁ ≠ 0)
    (hw₂ : (evalSL2 D A hcard γ).denom w₂ ≠ 0)
    (h1 : z ≠ (evalSL2 D A hcard γ).act w₂)
    (h2 : z₀ ≠ (evalSL2 D A hcard γ).act w₁) :
    crFactor D A hcard z z₀ w₁ w₂ γ - 1 =
      ((z - z₀) * (w₁ - w₂) * (evalSL2 D A hcard γ).chi w₁ * (evalSL2 D A hcard γ).chi w₂) /
        ((z - (evalSL2 D A hcard γ).act w₂) * (z₀ - (evalSL2 D A hcard γ).act w₁)) := by
  set M := evalSL2 D A hcard γ
  have hden : (z - M.act w₂) * (z₀ - M.act w₁) ≠ 0 :=
    mul_ne_zero (sub_ne_zero.mpr h1) (sub_ne_zero.mpr h2)
  simp only [crFactor]
  rw [div_sub_one hden]
  congr 1
  have hact := MobiusSL2.act_sub_act M hw₁ hw₂
  calc
    (z - M.act w₁) * (z₀ - M.act w₂) - (z - M.act w₂) * (z₀ - M.act w₁)
        = (z - z₀) * (M.act w₁ - M.act w₂) := by ring
    _ = (z - z₀) * ((w₁ - w₂) * M.chi w₁ * M.chi w₂) := by rw [hact]
    _ = (z - z₀) * (w₁ - w₂) * M.chi w₁ * M.chi w₂ := by ring

/-- Uniform lower bound on `‖z - (evalSL2 γ).act w‖` over all `γ : SWord g` whenever
`z, w ∈ extDomainScaled (7/8)` and `z` avoids the `Γ`-orbit of `w`. -/
lemma exists_orbit_dist_ge {n : ℕ} {D : DiskFamily n} {A : Finset (Fin n)}
    {hcard : 2 ≤ A.card} {ρ : ℝ} (hsep : IsSchottkySeparated D A hcard ρ)
    {z w : ℂ} (hz : z ∈ extDomainScaled D A hcard (7 / 8))
    (hw : w ∈ extDomainScaled D A hcard (7 / 8))
    (horbit : ∀ γ : SWord (A.card - 1), z ≠ (evalSL2 D A hcard γ).act w) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ γ : SWord (A.card - 1), δ ≤ ‖z - (evalSL2 D A hcard γ).act w‖ := by
  have hg_pos : 0 < A.card - 1 := by omega
  let s₀ : SignedGen (A.card - 1) := (⟨0, hg_pos⟩, true)
  have huniv : (Finset.univ : Finset (SignedGen (A.card - 1))).Nonempty := ⟨s₀, Finset.mem_univ _⟩
  let R_min : ℝ := Finset.univ.inf' huniv (schottkyRadius D A hcard)
  have hR_min_pos : 0 < R_min := by
    rw [Finset.lt_inf'_iff]; intro s _; exact schottkyRadius_pos D A hcard s
  let F : Finset (SWord (A.card - 1)) :=
    SWord.wordsOfLength (A.card - 1) 0 ∪ SWord.wordsOfLength (A.card - 1) 1 ∪
      SWord.wordsOfLength (A.card - 1) 2
  have hF_ne : F.Nonempty := ⟨1, Finset.mem_union_left _ (Finset.mem_union_left _
    ((SWord.mem_wordsOfLength_iff 0 1).mpr rfl))⟩
  let δ_fin : ℝ := F.inf' hF_ne (fun γ => ‖z - (evalSL2 D A hcard γ).act w‖)
  have hδ_fin_pos : 0 < δ_fin := by
    rw [Finset.lt_inf'_iff]; intro γ _
    exact norm_pos_iff.mpr (sub_ne_zero.mpr (horbit γ))
  refine ⟨min ((1 / 8) * R_min) δ_fin, lt_min (by positivity) hδ_fin_pos, fun γ => ?_⟩
  by_cases hlen3 : 3 ≤ γ.length
  · have hγ : γ ≠ 1 := fun h => by simp [h] at hlen3
    have hnil : γ.1 ≠ [] := fun h => hγ ((SWord.eq_one_iff_val_nil γ).mpr h)
    obtain ⟨s₁, hhead⟩ := Option.ne_none_iff_exists'.mp (List.head?_eq_none_iff.not.mpr hnil)
    have hact_mem := evalSL2_act_mem_scaled_of_length_ge_three hsep hhead hlen3 hw
    have hz_not : z ∉ closedBall (schottkyCenter D A hcard s₁) ((7 / 8) * schottkyRadius D A hcard s₁) :=
      fun h => hz (mem_iUnion.mpr ⟨s₁, h⟩)
    rw [mem_closedBall, not_le, dist_eq_norm] at hz_not
    rw [mem_closedBall, dist_eq_norm] at hact_mem
    have htri := dist_triangle z ((evalSL2 D A hcard γ).act w) (schottkyCenter D A hcard s₁)
    simp only [dist_eq_norm] at htri
    have hR_le : R_min ≤ schottkyRadius D A hcard s₁ :=
      Finset.inf'_le (schottkyRadius D A hcard) (Finset.mem_univ s₁)
    exact le_trans (min_le_left _ _) (by linarith)
  · have hmemF : γ ∈ F := by
      simp only [F, Finset.mem_union, SWord.mem_wordsOfLength_iff]
      omega
    exact le_trans (min_le_right _ _)
      (Finset.inf'_le (f := fun γ => ‖z - (evalSL2 D A hcard γ).act w‖) hmemF)

lemma summable_crFactor_sub_one {n : ℕ} {D : DiskFamily n} {A : Finset (Fin n)}
    {hcard : 2 ≤ A.card} {ρ : ℝ} (hsep : IsSchottkySeparated D A hcard ρ)
    {z z₀ w₁ w₂ : ℂ}
    (hz : z ∈ extDomainScaled D A hcard (7 / 8))
    (hz₀ : z₀ ∈ extDomainScaled D A hcard (7 / 8))
    (hw₁ : w₁ ∈ extDomainScaled D A hcard (7 / 8))
    (hw₂ : w₂ ∈ extDomainScaled D A hcard (7 / 8))
    (hzw₂ : ∀ γ : SWord (A.card - 1), z ≠ (evalSL2 D A hcard γ).act w₂)
    (hz₀w₁ : ∀ γ : SWord (A.card - 1), z₀ ≠ (evalSL2 D A hcard γ).act w₁) :
    Summable (fun γ : SWord (A.card - 1) => ‖crFactor D A hcard z z₀ w₁ w₂ γ - 1‖) := by
  obtain ⟨δ₁, hδ₁_pos, hdist₁⟩ := exists_orbit_dist_ge hsep hz hw₂ hzw₂
  obtain ⟨δ₂, hδ₂_pos, hdist₂⟩ := exists_orbit_dist_ge hsep hz₀ hw₁ hz₀w₁
  obtain ⟨C₀, hC₀_pos, hchi⟩ := norm_chi_sq_evalSL2_le_on_extDomainScaled hsep
  let M : ℝ := ‖z - z₀‖ * ‖w₁ - w₂‖ * C₀ / (δ₁ * δ₂)
  refine SWord.summable_of_geom_bound (C := M) (by positivity) hsep.rho_pos.le
    hsep.nat_coeff_mul_rho_lt_one (fun _ => norm_nonneg _) fun γ => ?_
  rw [crFactor_sub_one D A hcard (hchi γ w₁ hw₁).1 (hchi γ w₂ hw₂).1 (hzw₂ γ) (hz₀w₁ γ),
    norm_div, norm_mul, norm_mul, norm_mul, norm_mul]
  have hchi_prod : ‖(evalSL2 D A hcard γ).chi w₁‖ * ‖(evalSL2 D A hcard γ).chi w₂‖ ≤
      C₀ * ρ ^ γ.length := by
    have h1 := (hchi γ w₁ hw₁).2
    have h2 := (hchi γ w₂ hw₂).2
    have hsq : (‖(evalSL2 D A hcard γ).chi w₁‖ * ‖(evalSL2 D A hcard γ).chi w₂‖) ^ 2 ≤
        (C₀ * ρ ^ γ.length) ^ 2 := by
      rw [mul_pow, sq (C₀ * ρ ^ γ.length)]
      exact mul_le_mul h1 h2 (sq_nonneg _) (mul_nonneg hC₀_pos.le (pow_nonneg hsep.rho_pos.le _))
    nlinarith [norm_nonneg ((evalSL2 D A hcard γ).chi w₁),
      norm_nonneg ((evalSL2 D A hcard γ).chi w₂),
      mul_nonneg hC₀_pos.le (pow_nonneg hsep.rho_pos.le γ.length)]
  have hnum : ‖z - z₀‖ * ‖w₁ - w₂‖ * ‖(evalSL2 D A hcard γ).chi w₁‖ * ‖(evalSL2 D A hcard γ).chi w₂‖ ≤
      ‖z - z₀‖ * ‖w₁ - w₂‖ * (C₀ * ρ ^ γ.length) := by
    rw [mul_assoc (‖z - z₀‖ * ‖w₁ - w₂‖)]
    exact mul_le_mul_of_nonneg_left hchi_prod (by positivity)
  have hden : δ₁ * δ₂ ≤ ‖z - (evalSL2 D A hcard γ).act w₂‖ * ‖z₀ - (evalSL2 D A hcard γ).act w₁‖ :=
    mul_le_mul (hdist₁ γ) (hdist₂ γ) hδ₂_pos.le (norm_nonneg _)
  calc
    ‖z - z₀‖ * ‖w₁ - w₂‖ * ‖(evalSL2 D A hcard γ).chi w₁‖ * ‖(evalSL2 D A hcard γ).chi w₂‖ /
        (‖z - (evalSL2 D A hcard γ).act w₂‖ * ‖z₀ - (evalSL2 D A hcard γ).act w₁‖)
        ≤ ‖z - z₀‖ * ‖w₁ - w₂‖ * (C₀ * ρ ^ γ.length) / (δ₁ * δ₂) :=
          div_le_div₀ (mul_nonneg (by positivity) (mul_nonneg hC₀_pos.le (pow_nonneg hsep.rho_pos.le _)))
            hnum (mul_pos hδ₁_pos hδ₂_pos) hden
    _ = M * ρ ^ γ.length := by simp only [M]; ring

/-- **Step B (Cross-Ratio Miracle)**: for `z, z₀, w₁, w₂ ∈ extDomainScaled (7/8)` with `z` avoiding
the orbit of `w₂` and `z₀` avoiding the orbit of `w₁`, the cross-ratio of prime forms equals the
full `Γ`-product of elementary cross-ratios. -/
theorem omega_sk_crossRatio_eq_tprod {n : ℕ} {D : DiskFamily n} {A : Finset (Fin n)}
    {hcard : 2 ≤ A.card} {ρ : ℝ} (hsep : IsSchottkySeparated D A hcard ρ)
    {z z₀ w₁ w₂ : ℂ}
    (hz : z ∈ extDomainScaled D A hcard (7 / 8))
    (hz₀ : z₀ ∈ extDomainScaled D A hcard (7 / 8))
    (hw₁ : w₁ ∈ extDomainScaled D A hcard (7 / 8))
    (hw₂ : w₂ ∈ extDomainScaled D A hcard (7 / 8))
    (hzw₂ : ∀ γ : SWord (A.card - 1), z ≠ (evalSL2 D A hcard γ).act w₂)
    (hz₀w₁ : ∀ γ : SWord (A.card - 1), z₀ ≠ (evalSL2 D A hcard γ).act w₁) :
    (omega_sk D A hcard z w₁ * omega_sk D A hcard z₀ w₂) /
        (omega_sk D A hcard z w₂ * omega_sk D A hcard z₀ w₁) =
      ∏' γ : SWord (A.card - 1), crFactor D A hcard z z₀ w₁ w₂ γ := by
  have hsum_cr := summable_crFactor_sub_one hsep hz hz₀ hw₁ hw₂ hzw₂ hz₀w₁
  -- Split RHS at γ = 1 and reindex `{γ ≠ 1}` into `HalfSWord ⊕ HalfSWord`
  have hsplit := tprod_split_single hsum_cr 1
  have hsum_inl : Summable (fun γ : HalfSWord (A.card - 1) =>
      ‖crFactor D A hcard z z₀ w₁ w₂ γ.1 - 1‖) :=
    hsum_cr.comp_injective Subtype.val_injective
  have hsum_inr : Summable (fun γ : HalfSWord (A.card - 1) =>
      ‖crFactor D A hcard z z₀ w₁ w₂ γ.1⁻¹ - 1‖) :=
    hsum_cr.comp_injective (inv_injective.comp Subtype.val_injective)
  have hrhs_half :
      (∏' γ : {γ : SWord (A.card - 1) // γ ≠ 1}, crFactor D A hcard z z₀ w₁ w₂ γ.1) =
        ∏' γ : HalfSWord (A.card - 1),
          (crFactor D A hcard z z₀ w₁ w₂ γ.1 * crFactor D A hcard z z₀ w₁ w₂ γ.1⁻¹) := by
    let F : HalfSWord (A.card - 1) ⊕ HalfSWord (A.card - 1) → ℂ := fun x =>
      crFactor D A hcard z z₀ w₁ w₂ ((nonOneSWordEquivHalf (A.card - 1)).symm x).1
    have hF_inl : F ∘ Sum.inl = fun γ : HalfSWord (A.card - 1) =>
        crFactor D A hcard z z₀ w₁ w₂ γ.1 := funext fun _ => rfl
    have hF_inr : F ∘ Sum.inr = fun γ : HalfSWord (A.card - 1) =>
        crFactor D A hcard z z₀ w₁ w₂ γ.1⁻¹ := funext fun _ => rfl
    have hml : Multipliable (F ∘ Sum.inl) := by rw [hF_inl]; exact multipliable_of_summable_sub_one hsum_inl
    have hmr : Multipliable (F ∘ Sum.inr) := by rw [hF_inr]; exact multipliable_of_summable_sub_one hsum_inr
    calc
      (∏' γ : {γ : SWord (A.card - 1) // γ ≠ 1}, crFactor D A hcard z z₀ w₁ w₂ γ.1)
          = ∏' x : HalfSWord (A.card - 1) ⊕ HalfSWord (A.card - 1), F x :=
            (tprod_reindex (nonOneSWordEquivHalf (A.card - 1)).symm _).symm
      _ = (∏' γ : HalfSWord (A.card - 1), F (Sum.inl γ)) *
          (∏' γ : HalfSWord (A.card - 1), F (Sum.inr γ)) := Multipliable.tprod_sum hml hmr
      _ = (∏' γ : HalfSWord (A.card - 1), crFactor D A hcard z z₀ w₁ w₂ γ.1) *
          (∏' γ : HalfSWord (A.card - 1), crFactor D A hcard z z₀ w₁ w₂ γ.1⁻¹) := rfl
      _ = ∏' γ : HalfSWord (A.card - 1),
            (crFactor D A hcard z z₀ w₁ w₂ γ.1 * crFactor D A hcard z z₀ w₁ w₂ γ.1⁻¹) :=
            (tprod_mul_distrib (multipliable_of_summable_sub_one hsum_inl)
              (multipliable_of_summable_sub_one hsum_inr)).symm
  -- Rewrite LHS product via `tprod_mul_distrib` and `tprod_div_distrib`
  have hm1 := multipliable_of_summable_sub_one (summable_omegaFactor_sub_one hsep hz hw₁)
  have hm2 := multipliable_of_summable_sub_one (summable_omegaFactor_sub_one hsep hz₀ hw₂)
  have hm3 := multipliable_of_summable_sub_one (summable_omegaFactor_sub_one hsep hz hw₂)
  have hm4 := multipliable_of_summable_sub_one (summable_omegaFactor_sub_one hsep hz₀ hw₁)
  have hne_p3 : omegaProd D A hcard z w₂ ≠ 0 := by
    have hne := omega_sk_ne_zero hsep hz hw₂ (by simpa using hzw₂ 1) (fun γ _ => hzw₂ γ)
    exact right_ne_zero_of_mul hne
  have hne_p4 : omegaProd D A hcard z₀ w₁ ≠ 0 := by
    have hne := omega_sk_ne_zero hsep hz₀ hw₁ (by simpa using hz₀w₁ 1) (fun γ _ => hz₀w₁ γ)
    exact right_ne_zero_of_mul hne
  have hlhs_prod :
      (omegaProd D A hcard z w₁ * omegaProd D A hcard z₀ w₂) /
          (omegaProd D A hcard z w₂ * omegaProd D A hcard z₀ w₁) =
        ∏' γ : HalfSWord (A.card - 1),
          ((omegaFactor D A hcard z w₁ γ.1 * omegaFactor D A hcard z₀ w₂ γ.1) /
            (omegaFactor D A hcard z w₂ γ.1 * omegaFactor D A hcard z₀ w₁ γ.1)) := by
    simp only [omegaProd]
    rw [← tprod_mul_distrib hm1 hm2, ← tprod_mul_distrib hm3 hm4,
      ← tprod_div_distrib (hm1.mul hm2) (hm3.mul hm4) (by
        rw [tprod_mul_distrib hm3 hm4]; exact mul_ne_zero hne_p3 hne_p4)]
  -- Pointwise identity for each `γ : HalfSWord`
  have hpt : ∀ γ : HalfSWord (A.card - 1),
      (omegaFactor D A hcard z w₁ γ.1 * omegaFactor D A hcard z₀ w₂ γ.1) /
          (omegaFactor D A hcard z w₂ γ.1 * omegaFactor D A hcard z₀ w₁ γ.1) =
        crFactor D A hcard z z₀ w₁ w₂ γ.1 * crFactor D A hcard z z₀ w₁ w₂ γ.1⁻¹ := by
    intro γ
    set M := evalSL2 D A hcard γ.1
    have hMinv : evalSL2 D A hcard γ.1⁻¹ = M⁻¹ := evalSL2_inv D A hcard γ.1
    have hzz : z - M.act z ≠ 0 := sub_ne_zero.mpr (sub_act_ne_zero_on_extDomainScaled hsep γ.2.1 hz)
    have hz₀z₀ : z₀ - M.act z₀ ≠ 0 := sub_ne_zero.mpr (sub_act_ne_zero_on_extDomainScaled hsep γ.2.1 hz₀)
    have hw₁w₁ : w₁ - M.act w₁ ≠ 0 := sub_ne_zero.mpr (sub_act_ne_zero_on_extDomainScaled hsep γ.2.1 hw₁)
    have hw₂w₂ : w₂ - M.act w₂ ≠ 0 := sub_ne_zero.mpr (sub_act_ne_zero_on_extDomainScaled hsep γ.2.1 hw₂)
    have hcr_inv :
        ((w₁ - M.act z) * (w₂ - M.act z₀)) / ((w₂ - M.act z) * (w₁ - M.act z₀)) =
          crFactor D A hcard z z₀ w₁ w₂ γ.1⁻¹ := by
      have hden_z : M.denom z ≠ 0 := evalSL2_denom_ne_zero_on_extDomainScaled hsep γ.1 hz
      have hden_z₀ : M.denom z₀ ≠ 0 := evalSL2_denom_ne_zero_on_extDomainScaled hsep γ.1 hz₀
      have hden_w₁_inv : M⁻¹.denom w₁ ≠ 0 := by
        rw [← hMinv]; exact evalSL2_denom_ne_zero_on_extDomainScaled hsep γ.1⁻¹ hw₁
      have hden_w₂_inv : M⁻¹.denom w₂ ≠ 0 := by
        rw [← hMinv]; exact evalSL2_denom_ne_zero_on_extDomainScaled hsep γ.1⁻¹ hw₂
      have hden_act_z : M⁻¹.denom (M.act z) ≠ 0 := MobiusSL2.denom_inv_act_ne_zero M hden_z
      have hden_act_z₀ : M⁻¹.denom (M.act z₀) ≠ 0 := MobiusSL2.denom_inv_act_ne_zero M hden_z₀
      have hcr := mobius_crossRatio_inv M⁻¹ hden_w₁_inv hden_w₂_inv hden_act_z hden_act_z₀
      rw [MobiusSL2.act_inv M hden_z, MobiusSL2.act_inv M hden_z₀] at hcr
      simp only [crFactor, hMinv]
      rw [mul_comm (w₂ - M.act z) (w₁ - M.act z₀), ← hcr]
      congr 1 <;> ring
    rw [← hcr_inv]
    simp only [omegaFactor, crFactor]
    have hcancel :
        (((z - M.act w₁) * (w₁ - M.act z) / ((z - M.act z) * (w₁ - M.act w₁))) *
          ((z₀ - M.act w₂) * (w₂ - M.act z₀) / ((z₀ - M.act z₀) * (w₂ - M.act w₂)))) /
        (((z - M.act w₂) * (w₂ - M.act z) / ((z - M.act z) * (w₂ - M.act w₂))) *
          ((z₀ - M.act w₁) * (w₁ - M.act z₀) / ((z₀ - M.act z₀) * (w₁ - M.act w₁)))) =
        (((z - M.act w₁) * (z₀ - M.act w₂)) / ((z - M.act w₂) * (z₀ - M.act w₁))) *
          (((w₁ - M.act z) * (w₂ - M.act z₀)) / ((w₂ - M.act z) * (w₁ - M.act z₀))) := by
      have hzw₂' : z - M.act w₂ ≠ 0 := sub_ne_zero.mpr (hzw₂ γ.1)
      have hz₀w₁' : z₀ - M.act w₁ ≠ 0 := sub_ne_zero.mpr (hz₀w₁ γ.1)
      have hw₂z' : w₂ - M.act z ≠ 0 := by
        apply sub_ne_zero.mpr; intro heq
        apply hzw₂ γ.1⁻¹
        rw [hMinv, heq, MobiusSL2.act_inv M (evalSL2_denom_ne_zero_on_extDomainScaled hsep γ.1 hz)]
      have hw₁z₀' : w₁ - M.act z₀ ≠ 0 := by
        apply sub_ne_zero.mpr; intro heq
        apply hz₀w₁ γ.1⁻¹
        rw [hMinv, heq, MobiusSL2.act_inv M (evalSL2_denom_ne_zero_on_extDomainScaled hsep γ.1 hz₀)]
      field_simp [hzz, hz₀z₀, hw₁w₁, hw₂w₂, hzw₂', hz₀w₁', hw₂z', hw₁z₀']
    exact hcancel
  have hfun_eq :
      (∏' γ : HalfSWord (A.card - 1),
        (omegaFactor D A hcard z w₁ γ.1 * omegaFactor D A hcard z₀ w₂ γ.1) /
          (omegaFactor D A hcard z w₂ γ.1 * omegaFactor D A hcard z₀ w₁ γ.1)) =
      ∏' γ : HalfSWord (A.card - 1),
        (crFactor D A hcard z z₀ w₁ w₂ γ.1 * crFactor D A hcard z z₀ w₁ w₂ γ.1⁻¹) := by
    congr 1; funext γ; exact hpt γ
  have hcr1 : crFactor D A hcard z z₀ w₁ w₂ 1 = ((z - w₁) * (z₀ - w₂)) / ((z - w₂) * (z₀ - w₁)) := by
    simp [crFactor]
  rw [hsplit, hrhs_half, ← hfun_eq, ← hlhs_prod, hcr1, div_mul_div_comm]
  simp only [omega_sk]
  congr 1 <;> ring


/-! ### Section 4B: Step C — Right-Coset × ℤ Decomposition and Telescoping to `burnsideExpP` -/

/-- Integer power `θ_k^m` of the `k`-th positive Schottky generator in `SWord g`. -/
def zpowGen {g : ℕ} (k : Fin g) (m : ℤ) : SWord g :=
  (SWord.ofGen (k, true)) ^ m

lemma zpowGen_natCast_val {g : ℕ} (k : Fin g) (m : ℕ) :
    (zpowGen k (m : ℤ)).1 = List.replicate m (k, true) := by
  induction m with
  | zero => simp [zpowGen]
  | succ m ih =>
    have hmul : zpowGen k ((m + 1 : ℕ) : ℤ) = SWord.ofGen (k, true) * zpowGen k (m : ℤ) := by
      simp only [zpowGen, Nat.cast_add, Nat.cast_one, add_comm (m : ℤ) 1, zpow_add, zpow_one]
    rw [hmul, SWord.mul_val, SWord.ofGen_val, ih]
    cases m with
    | zero => simp [reduceAppend, reduceCons]
    | succ d =>
      simp only [reduceAppend, reduceCons, List.replicate_succ, SignedGen.inv, Bool.not_true,
        Prod.mk.injEq, true_and, Bool.true_eq_false, ↓reduceIte]

lemma invList_replicate {g : ℕ} (m : ℕ) (s : SignedGen g) :
    invList (List.replicate m s) = List.replicate m s.inv := by
  simp [invList, List.map_replicate, List.reverse_replicate]

lemma zpowGen_neg_natCast_val {g : ℕ} (k : Fin g) (m : ℕ) :
    (zpowGen k (-(m : ℤ))).1 = List.replicate m (k, false) := by
  have hinv : zpowGen k (-(m : ℤ)) = (zpowGen k (m : ℤ))⁻¹ := by
    simp only [zpowGen, zpow_neg]
  rw [hinv, SWord.inv_val, zpowGen_natCast_val, invList_replicate]
  rfl

lemma zpowGen_length {g : ℕ} (k : Fin g) (m : ℤ) :
    (zpowGen k m).length = m.natAbs := by
  cases m with
  | ofNat d =>
    simp [SWord.length, zpowGen_natCast_val]
  | negSucc d =>
    have hEq : Int.negSucc d = -((d + 1 : ℕ) : ℤ) := by omega
    rw [hEq, SWord.length, zpowGen_neg_natCast_val, List.length_replicate, Int.natAbs_neg,
      Int.natAbs_natCast]

private lemma isReduced_append_of_boundary {g : ℕ} :
    ∀ {l₁ l₂ : List (SignedGen g)}, IsReduced l₁ → IsReduced l₂ →
      (∀ s₁ s₂, l₁.getLast? = some s₁ → l₂.head? = some s₂ → s₁ ≠ s₂.inv) →
      IsReduced (l₁ ++ l₂)
  | [], _, _, h2, _ => h2
  | [a], [], _, _, _ => trivial
  | [a], b :: rest, _, h2, hb =>
    ⟨hb a b rfl rfl, h2⟩
  | a :: b :: rest, l₂, h1, h2, hb =>
    ⟨h1.1, isReduced_append_of_boundary h1.2 h2 fun s₁ s₂ hs₁ hs₂ =>
      hb s₁ s₂ (by simpa using hs₁) hs₂⟩

private lemma reduceAppend_eq_append_of_isReduced {g : ℕ} :
    ∀ {l₁ l₂ : List (SignedGen g)}, IsReduced (l₁ ++ l₂) → reduceAppend l₁ l₂ = l₁ ++ l₂
  | [], _, _ => rfl
  | [a], [], _ => rfl
  | [a], b :: rest, h => by
    simp only [reduceAppend, reduceCons, List.cons_append, List.nil_append]
    simp [h.1]
  | a :: b :: rest, l₂, h => by
    have ih := reduceAppend_eq_append_of_isReduced (l₁ := b :: rest) (l₂ := l₂) h.2
    simp only [reduceAppend] at ih ⊢
    rw [ih]
    simp only [reduceCons, List.cons_append]
    simp [h.1]

lemma coset_mul_zpowGen_val {g : ℕ} {k : Fin g} (η : RightCosetRep g k) (m : ℤ) :
    (η.1 * zpowGen k m).1 = η.1.1 ++ (zpowGen k m).1 := by
  rw [SWord.mul_val]
  refine reduceAppend_eq_append_of_isReduced ?_
  refine isReduced_append_of_boundary η.1.2 (zpowGen k m).2 fun s₁ s₂ hs₁ hs₂ => ?_
  have h1 : s₁.1 ≠ k := η.last_fst_ne hs₁
  have h2 : s₂.1 = k := by
    cases m with
    | ofNat d =>
      simp only [Int.ofNat_eq_natCast] at hs₂
      rw [zpowGen_natCast_val] at hs₂
      cases d with
      | zero => simp at hs₂
      | succ d => simp [List.replicate_succ] at hs₂; subst hs₂; rfl
    | negSucc d =>
      have hEq : Int.negSucc d = -((d + 1 : ℕ) : ℤ) := by omega
      rw [hEq, zpowGen_neg_natCast_val] at hs₂
      simp [List.replicate_succ] at hs₂; subst hs₂; rfl
  intro heq
  apply h1
  have := congrArg Prod.fst heq
  simpa [SignedGen.inv, h2] using this

private def stripLeftK {g : ℕ} (k : Fin g) : List (SignedGen g) → List (SignedGen g)
  | [] => []
  | s :: rest => if s.1 = k then stripLeftK k rest else s :: rest

private def takeLeftK {g : ℕ} (k : Fin g) : List (SignedGen g) → List (SignedGen g)
  | [] => []
  | s :: rest => if s.1 = k then s :: takeLeftK k rest else []

private lemma takeLeftK_append_stripLeftK {g : ℕ} (k : Fin g) (l : List (SignedGen g)) :
    takeLeftK k l ++ stripLeftK k l = l := by
  induction l with
  | nil => rfl
  | cons s rest ih =>
    simp only [takeLeftK, stripLeftK]
    split_ifs <;> simp [ih]

private lemma takeLeftK_mem_fst {g : ℕ} (k : Fin g) (l : List (SignedGen g)) :
    ∀ s ∈ takeLeftK k l, s.1 = k := by
  induction l with
  | nil => simp [takeLeftK]
  | cons a rest ih =>
    simp only [takeLeftK]
    split_ifs with h
    · intro s hs
      rcases List.mem_cons.mp hs with rfl | hs'
      · exact h
      · exact ih s hs'
    · simp

private lemma stripLeftK_head_ne {g : ℕ} (k : Fin g) (l : List (SignedGen g)) :
    ∀ s, (stripLeftK k l).head? = some s → s.1 ≠ k := by
  induction l with
  | nil => simp [stripLeftK]
  | cons a rest ih =>
    simp only [stripLeftK]
    split_ifs with h
    · exact ih
    · intro s hs; simp at hs; subst hs; exact h

private lemma takeLeftK_append_eq {g : ℕ} (k : Fin g) (l₁ l₂ : List (SignedGen g))
    (h₁ : ∀ s ∈ l₁, s.1 = k) (h₂ : ∀ s, l₂.head? = some s → s.1 ≠ k) :
    takeLeftK k (l₁ ++ l₂) = l₁ ∧ stripLeftK k (l₁ ++ l₂) = l₂ := by
  induction l₁ with
  | nil =>
    cases l₂ with
    | nil => simp [takeLeftK, stripLeftK]
    | cons b bs =>
      have hb : b.1 ≠ k := h₂ b rfl
      simp [takeLeftK, stripLeftK, hb]
  | cons a rest ih =>
    have ha : a.1 = k := h₁ a (by simp)
    have hrest := ih (fun s hs => h₁ s (by simp [hs]))
    simp [takeLeftK, stripLeftK, ha, hrest.1, hrest.2]

private def tailExpK {g : ℕ} : List (SignedGen g) → ℤ
  | [] => 0
  | (_, true) :: rest => ((rest.length + 1 : ℕ) : ℤ)
  | (_, false) :: rest => -((rest.length + 1 : ℕ) : ℤ)

private lemma isReduced_all_fst_eq_replicate {g : ℕ} (k : Fin g) :
    ∀ (l : List (SignedGen g)), IsReduced l → (∀ s ∈ l, s.1 = k) →
      l = (zpowGen k (tailExpK l)).1
  | [], _, _ => by simp [tailExpK, zpowGen]
  | [(j, true)], _, hall => by
    have hj : j = k := hall (j, true) (by simp)
    rw [hj]
    have h1 := zpowGen_natCast_val k 1
    simpa [tailExpK] using h1.symm
  | [(j, false)], _, hall => by
    have hj : j = k := hall (j, false) (by simp)
    rw [hj]
    have h1 := zpowGen_neg_natCast_val k 1
    simpa [tailExpK] using h1.symm
  | (j₁, b₁) :: (j₂, b₂) :: rest, hred, hall => by
    have hj₁ : j₁ = k := hall (j₁, b₁) (by simp)
    have hj₂ : j₂ = k := hall (j₂, b₂) (by simp)
    rw [hj₁, hj₂] at hred ⊢
    have hb : b₁ = b₂ := by
      cases b₁ <;> cases b₂
      · rfl
      · exact absurd rfl hred.1
      · exact absurd rfl hred.1
      · rfl
    rw [hb] at hred ⊢
    have ih := isReduced_all_fst_eq_replicate k ((k, b₂) :: rest) hred.2
      (fun s hs => hall s (by simp only [List.mem_cons] at hs ⊢; rcases hs with rfl | hs'; exact Or.inr (Or.inl (by rw [hj₂])); exact Or.inr (Or.inr hs')))
    cases b₂
    · simp only [tailExpK, List.length_cons] at ih ⊢
      rw [zpowGen_neg_natCast_val] at ih ⊢
      rw [List.replicate_succ, ← ih]
    · simp only [tailExpK, List.length_cons] at ih ⊢
      rw [zpowGen_natCast_val] at ih ⊢
      rw [List.replicate_succ, ← ih]

private lemma tailExpK_zpowGen {g : ℕ} (k : Fin g) (m : ℤ) :
    tailExpK (zpowGen k m).1 = m := by
  cases m with
  | ofNat d =>
    simp only [Int.ofNat_eq_natCast]
    rw [zpowGen_natCast_val]
    cases d with
    | zero => rfl
    | succ d => simp [List.replicate_succ, tailExpK]
  | negSucc d =>
    have hEq : Int.negSucc d = -((d + 1 : ℕ) : ℤ) := by omega
    rw [hEq, zpowGen_neg_natCast_val]
    simp [List.replicate_succ, tailExpK]

/-- Exact right-coset decomposition `RightCosetRep g k × ℤ ≃ SWord g` sending `(η, m) ↦ η * θ_k^m`. -/
def cosetZEquiv (g : ℕ) (k : Fin g) : RightCosetRep g k × ℤ ≃ SWord g where
  toFun p := p.1.1 * zpowGen k p.2
  invFun w :=
    let pref := (stripLeftK k w.1.reverse).reverse
    let suf := (takeLeftK k w.1.reverse).reverse
    have hdecomp : pref ++ suf = w.1 := by
      simp only [pref, suf, ← List.reverse_append, takeLeftK_append_stripLeftK, List.reverse_reverse]
    have hred_pref : IsReduced pref := isReduced_left_of_append (hdecomp.symm ▸ w.2)
    have hlast_ne : ∀ s, pref.getLast? = some s → s.1 ≠ k := by
      intro s hs
      have hhead : (stripLeftK k w.1.reverse).head? = some s := by
        simpa [pref, List.head?_reverse] using hs
      exact stripLeftK_head_ne k w.1.reverse s hhead
    (⟨⟨pref, hred_pref⟩,
      fun h => hlast_ne (k, true) h rfl,
      fun h => hlast_ne (k, false) h rfl⟩,
     tailExpK suf)
  left_inv p := by
    rcases p with ⟨η, m⟩
    have hval := coset_mul_zpowGen_val η m
    have hrev : (η.1 * zpowGen k m).1.reverse = (zpowGen k m).1.reverse ++ η.1.1.reverse := by
      rw [hval, List.reverse_append]
    have h₁ : ∀ s ∈ (zpowGen k m).1.reverse, s.1 = k := by
      intro s hs
      rw [List.mem_reverse] at hs
      cases m with
      | ofNat d =>
        simp only [Int.ofNat_eq_natCast] at hs
        rw [zpowGen_natCast_val, List.mem_replicate] at hs
        rw [hs.2]
      | negSucc d =>
        have hEq : Int.negSucc d = -((d + 1 : ℕ) : ℤ) := by omega
        rw [hEq, zpowGen_neg_natCast_val, List.mem_replicate] at hs
        rw [hs.2]
    have h₂ : ∀ s, η.1.1.reverse.head? = some s → s.1 ≠ k := by
      intro s hs
      rw [List.head?_reverse] at hs
      exact η.last_fst_ne hs
    have hsplit := takeLeftK_append_eq k (zpowGen k m).1.reverse η.1.1.reverse h₁ h₂
    ext
    · simp only [hrev, hsplit.2, List.reverse_reverse]
    · simp only [hrev, hsplit.1, List.reverse_reverse, tailExpK_zpowGen]
  right_inv w := by
    apply Subtype.ext
    dsimp only
    let pref := (stripLeftK k w.1.reverse).reverse
    let suf := (takeLeftK k w.1.reverse).reverse
    have hdecomp : pref ++ suf = w.1 := by
      simp only [pref, suf, ← List.reverse_append, takeLeftK_append_stripLeftK, List.reverse_reverse]
    have hred_suf : IsReduced suf := isReduced_right_of_append (hdecomp.symm ▸ w.2)
    have hsuf_all : ∀ s ∈ suf, s.1 = k := by
      intro s hs
      rw [List.mem_reverse] at hs
      exact takeLeftK_mem_fst k w.1.reverse s hs
    have hsuf_eq : suf = (zpowGen k (tailExpK suf)).1 :=
      isReduced_all_fst_eq_replicate k suf hred_suf hsuf_all
    have hred_pref : IsReduced pref := isReduced_left_of_append (hdecomp.symm ▸ w.2)
    have hlast_ne : ∀ s, pref.getLast? = some s → s.1 ≠ k := by
      intro s hs
      have hhead : (stripLeftK k w.1.reverse).head? = some s := by
        simpa [pref, List.head?_reverse] using hs
      exact stripLeftK_head_ne k w.1.reverse s hhead
    let η : RightCosetRep g k := ⟨⟨pref, hred_pref⟩,
      fun h => hlast_ne (k, true) h rfl, fun h => hlast_ne (k, false) h rfl⟩
    change (η.1 * zpowGen k (tailExpK suf)).1 = w.1
    rw [coset_mul_zpowGen_val η]
    change pref ++ (zpowGen k (tailExpK suf)).1 = w.1
    rw [← hsuf_eq, hdecomp]


/-- Fubini theorem for absolutely convergent complex infinite products over a product type `α × β`. -/
theorem tprod_prod_of_summable_sub_one {α β : Type*} {f : α × β → ℂ}
    (hsum : Summable (fun p : α × β => ‖f p - 1‖)) (hne : ∀ p, f p ≠ 0) :
    ∏' p : α × β, f p = ∏' a : α, ∏' b : β, f (a, b) := by
  have hlog : Summable (fun p : α × β => Complex.log (f p)) :=
    summable_log_of_summable_sub_one hsum
  have hlog_b : ∀ a : α, Summable (fun b : β => Complex.log (f (a, b))) :=
    hlog.prod_factor
  have hfib : HasSum (fun a : α => ∑' b : β, Complex.log (f (a, b)))
      (∑' p : α × β, Complex.log (f p)) :=
    hlog.hasSum.prod_fiberwise (fun a => (hlog_b a).hasSum)
  have hexp_prod : HasProd (fun a : α => Complex.exp (∑' b : β, Complex.log (f (a, b))))
      (Complex.exp (∑' p : α × β, Complex.log (f p))) := by
    have ht : Tendsto (fun F : Finset α => Complex.exp (∑ a ∈ F, ∑' b : β, Complex.log (f (a, b))))
        atTop (𝓝 (Complex.exp (∑' p : α × β, Complex.log (f p)))) :=
      (Complex.continuous_exp.tendsto _).comp hfib
    exact ht.congr fun F => Complex.exp_sum F _
  rw [← cexp_tsum_log_eq_tprod_of_summable_sub_one hsum hne, ← hexp_prod.tprod_eq]
  congr 1; funext a
  exact cexp_tsum_log_eq_tprod_of_summable_sub_one
    (hsum.comp_injective (Prod.mk_right_injective a)) (fun b => hne (a, b))

/-- Symmetric `Icc (-M) M` partial products converge to the unordered `ℤ`-indexed infinite product. -/
lemma tendsto_tprod_int_Icc {f : ℤ → ℂ} (hf : Multipliable f) :
    Tendsto (fun M : ℕ => ∏ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), f m) atTop (𝓝 (∏' m : ℤ, f m)) := by
  have hcofinal : Tendsto (fun M : ℕ => Finset.Icc (-(M : ℤ)) (M : ℤ)) atTop atTop := by
    refine tendsto_atTop_atTop.mpr fun F => ?_
    refine ⟨F.sup Int.natAbs, fun M hM x hx => ?_⟩
    rw [Finset.mem_Icc]
    have hx_le : x.natAbs ≤ M := (Finset.le_sup (f := Int.natAbs) hx).trans hM
    omega
  exact hf.hasProd.comp hcofinal

/-- Exact telescoping product `∏_{m=-M}^{M} p m / p (m + 1) = p (-M) / p (M + 1)`. -/
lemma prod_Icc_telescope {p : ℤ → ℂ} (hne : ∀ m : ℤ, p m ≠ 0) (M : ℕ) :
    (∏ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), p m / p (m + 1)) = p (-(M : ℤ)) / p ((M : ℤ) + 1) := by
  induction M with
  | zero =>
    simp
  | succ M ih =>
    have hsplit : Finset.Icc (-((M + 1 : ℕ) : ℤ)) ((M + 1 : ℕ) : ℤ) =
        insert (-((M + 1 : ℕ) : ℤ))
          (insert ((M + 1 : ℕ) : ℤ) (Finset.Icc (-(M : ℤ)) (M : ℤ))) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have h1 : -((M + 1 : ℕ) : ℤ) ∉ insert ((M + 1 : ℕ) : ℤ) (Finset.Icc (-(M : ℤ)) (M : ℤ)) := by
      simp only [Finset.mem_insert, Finset.mem_Icc]; omega
    have h2 : ((M + 1 : ℕ) : ℤ) ∉ Finset.Icc (-(M : ℤ)) (M : ℤ) := by
      simp only [Finset.mem_Icc]; omega
    rw [hsplit, Finset.prod_insert h1, Finset.prod_insert h2, ih]
    have hneg_add : -((M + 1 : ℕ) : ℤ) + 1 = -(M : ℤ) := by omega
    have hpos_eq : ((M + 1 : ℕ) : ℤ) = (M : ℤ) + 1 := by omega
    rw [hneg_add, hpos_eq]
    have ha : p (-(M : ℤ)) ≠ 0 := hne _
    have hb : p ((M : ℤ) + 1) ≠ 0 := hne _
    have hc : p ((M : ℤ) + 1 + 1) ≠ 0 := hne _
    field_simp [ha, hb, hc]

/-- For every `w ∈ extDomainScaled (7/8)`, `θ_k^m(w) → attPt k` as `m → +∞`. -/
lemma tendsto_evalSL2_zpow_pos {n : ℕ} {D : DiskFamily n} {A : Finset (Fin n)}
    {hcard : 2 ≤ A.card} {ρ : ℝ} (hsep : IsSchottkySeparated D A hcard ρ)
    (k : Fin (A.card - 1)) {w : ℂ} (hw : w ∈ extDomainScaled D A hcard (7 / 8)) :
    Tendsto (fun m : ℕ => (evalSL2 D A hcard (zpowGen k (m : ℤ))).act w) atTop
      (𝓝 (attPt D A hcard k)) := by
  obtain ⟨C₀, hC₀_pos, hchi⟩ := norm_chi_sq_evalSL2_le_on_extDomainScaled hsep
  have hatt_fix : ∀ m : ℕ,
      (evalSL2 D A hcard (zpowGen k (m : ℤ))).denom (attPt D A hcard k) ≠ 0 ∧
      (evalSL2 D A hcard (zpowGen k (m : ℤ))).act (attPt D A hcard k) = attPt D A hcard k ∧
      ‖(evalSL2 D A hcard (zpowGen k (m : ℤ))).chi (attPt D A hcard k)‖ ≤ 1 := by
    intro m
    induction m with
    | zero =>
      simp [zpowGen]
    | succ m ih =>
      have hmul : evalSL2 D A hcard (zpowGen k ((m + 1 : ℕ) : ℤ)) =
          genSL2 D A hcard k * evalSL2 D A hcard (zpowGen k (m : ℤ)) := by
        have hz : zpowGen k ((m + 1 : ℕ) : ℤ) = SWord.ofGen (k, true) * zpowGen k (m : ℤ) := by
          simp only [zpowGen, Nat.cast_add, Nat.cast_one, add_comm (m : ℤ) 1, zpow_add, zpow_one]
        rw [hz, evalSL2_mul, evalSL2_ofGen]
        rfl
      rw [hmul, MobiusSL2.denom_mul _ _ ih.1, MobiusSL2.act_mul _ _ ih.1, MobiusSL2.chi_mul _ _ ih.1,
        ih.2.1]
      refine ⟨mul_ne_zero (genSL2_denom_attPt_ne_zero D A hcard k) ih.1,
        act_genSL2_attPt D A hcard k, ?_⟩
      rw [norm_mul]
      have hlt := (norm_chi_genSL2_attPt_lt_one D A hcard k).le
      calc
        ‖(genSL2 D A hcard k).chi (attPt D A hcard k)‖ *
            ‖(evalSL2 D A hcard (zpowGen k (m : ℤ))).chi (attPt D A hcard k)‖
            ≤ 1 * 1 := mul_le_mul hlt ih.2.2 (norm_nonneg _) zero_le_one
        _ = 1 := one_mul 1
  have hgeom : Tendsto (fun m : ℕ => (‖w - attPt D A hcard k‖ * Real.sqrt C₀) * (Real.sqrt ρ) ^ m)
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun m : ℕ => (Real.sqrt ρ) ^ m) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (Real.sqrt_nonneg ρ)
        (lt_trans hsep.sqrt_rho_lt_half (by norm_num))
    simpa using h1.const_mul (‖w - attPt D A hcard k‖ * Real.sqrt C₀)
  have hsub : Tendsto (fun m : ℕ => (evalSL2 D A hcard (zpowGen k (m : ℤ))).act w - attPt D A hcard k)
      atTop (𝓝 0) := by
    refine squeeze_zero_norm' (Eventually.of_forall fun m => ?_) hgeom
    have hfix := hatt_fix m
    have hw_den := (hchi (zpowGen k (m : ℤ)) w hw).1
    have hw_chi_sq := (hchi (zpowGen k (m : ℤ)) w hw).2
    rw [zpowGen_length] at hw_chi_sq
    have hchi_le : ‖(evalSL2 D A hcard (zpowGen k (m : ℤ))).chi w‖ ≤ Real.sqrt C₀ * (Real.sqrt ρ) ^ m := by
      have hsq : ‖(evalSL2 D A hcard (zpowGen k (m : ℤ))).chi w‖ ^ 2 ≤
          (Real.sqrt C₀ * (Real.sqrt ρ) ^ m) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hC₀_pos.le, ← pow_mul, mul_comm m 2, pow_mul,
          Real.sq_sqrt hsep.rho_pos.le]
        simpa using hw_chi_sq
      nlinarith [norm_nonneg ((evalSL2 D A hcard (zpowGen k (m : ℤ))).chi w),
        mul_nonneg (Real.sqrt_nonneg C₀) (pow_nonneg (Real.sqrt_nonneg ρ) m)]
    conv_lhs => rw [← hfix.2.1]
    rw [MobiusSL2.act_sub_act _ hw_den hfix.1, norm_mul, norm_mul]
    calc
      ‖w - attPt D A hcard k‖ * ‖(evalSL2 D A hcard (zpowGen k (m : ℤ))).chi w‖ *
          ‖(evalSL2 D A hcard (zpowGen k (m : ℤ))).chi (attPt D A hcard k)‖
          ≤ ‖w - attPt D A hcard k‖ * (Real.sqrt C₀ * (Real.sqrt ρ) ^ m) * 1 := by
            refine mul_le_mul ?_ hfix.2.2 (norm_nonneg _) (by positivity)
            exact mul_le_mul_of_nonneg_left hchi_le (norm_nonneg _)
      _ = ‖w - attPt D A hcard k‖ * Real.sqrt C₀ * (Real.sqrt ρ) ^ m := by ring
  simpa only [sub_add_cancel, zero_add] using hsub.add (tendsto_const_nhds (x := attPt D A hcard k))

/-- For every `w ∈ extDomainScaled (7/8)`, `θ_k^{-m}(w) → repPt k` as `m → +∞`. -/
lemma tendsto_evalSL2_zpow_neg {n : ℕ} {D : DiskFamily n} {A : Finset (Fin n)}
    {hcard : 2 ≤ A.card} {ρ : ℝ} (hsep : IsSchottkySeparated D A hcard ρ)
    (k : Fin (A.card - 1)) {w : ℂ} (hw : w ∈ extDomainScaled D A hcard (7 / 8)) :
    Tendsto (fun m : ℕ => (evalSL2 D A hcard (zpowGen k (-(m : ℤ)))).act w) atTop
      (𝓝 (repPt D A hcard k)) := by
  obtain ⟨C₀, hC₀_pos, hchi⟩ := norm_chi_sq_evalSL2_le_on_extDomainScaled hsep
  have hinv_chi_le : ‖(genSL2 D A hcard k)⁻¹.chi (repPt D A hcard k)‖ ≤ 1 := by
    have hgt := one_lt_norm_chi_genSL2_repPt D A hcard k
    have hchi_inv : (genSL2 D A hcard k)⁻¹.chi (repPt D A hcard k) =
        ((genSL2 D A hcard k).chi (repPt D A hcard k))⁻¹ := by
      have h := MobiusSL2.chi_inv (genSL2 D A hcard k) (genSL2_denom_repPt_ne_zero D A hcard k)
      rw [act_genSL2_repPt] at h
      exact eq_inv_of_mul_eq_one_left h
    rw [hchi_inv, norm_inv]
    exact inv_le_one_of_one_le₀ hgt.le
  have hrep_fix : ∀ m : ℕ,
      (evalSL2 D A hcard (zpowGen k (-(m : ℤ)))).denom (repPt D A hcard k) ≠ 0 ∧
      (evalSL2 D A hcard (zpowGen k (-(m : ℤ)))).act (repPt D A hcard k) = repPt D A hcard k ∧
      ‖(evalSL2 D A hcard (zpowGen k (-(m : ℤ)))).chi (repPt D A hcard k)‖ ≤ 1 := by
    intro m
    induction m with
    | zero =>
      simp [zpowGen]
    | succ m ih =>
      have hmul : evalSL2 D A hcard (zpowGen k (-((m + 1 : ℕ) : ℤ))) =
          (genSL2 D A hcard k)⁻¹ * evalSL2 D A hcard (zpowGen k (-(m : ℤ))) := by
        have hz : zpowGen k (-((m + 1 : ℕ) : ℤ)) =
            SWord.ofGen (k, false) * zpowGen k (-(m : ℤ)) := by
          have h1 : SWord.ofGen (k, false) = (SWord.ofGen (k, true))⁻¹ := by rw [SWord.ofGen_inv]; rfl
          rw [h1]
          simp only [zpowGen, Nat.cast_add, Nat.cast_one, neg_add, add_comm (-(m : ℤ)) (-1),
            zpow_add, zpow_neg_one]
        rw [hz, evalSL2_mul, evalSL2_ofGen]
        rfl
      rw [hmul, MobiusSL2.denom_mul _ _ ih.1, MobiusSL2.act_mul _ _ ih.1, MobiusSL2.chi_mul _ _ ih.1,
        ih.2.1]
      refine ⟨mul_ne_zero (genSL2_inv_denom_repPt_ne_zero D A hcard k) ih.1,
        act_genSL2_inv_repPt D A hcard k, ?_⟩
      rw [norm_mul]
      calc
        ‖(genSL2 D A hcard k)⁻¹.chi (repPt D A hcard k)‖ *
            ‖(evalSL2 D A hcard (zpowGen k (-(m : ℤ)))).chi (repPt D A hcard k)‖
            ≤ 1 * 1 := mul_le_mul hinv_chi_le ih.2.2 (norm_nonneg _) zero_le_one
        _ = 1 := one_mul 1
  have hgeom : Tendsto (fun m : ℕ => (‖w - repPt D A hcard k‖ * Real.sqrt C₀) * (Real.sqrt ρ) ^ m)
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun m : ℕ => (Real.sqrt ρ) ^ m) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (Real.sqrt_nonneg ρ)
        (lt_trans hsep.sqrt_rho_lt_half (by norm_num))
    simpa using h1.const_mul (‖w - repPt D A hcard k‖ * Real.sqrt C₀)
  have hsub : Tendsto (fun m : ℕ => (evalSL2 D A hcard (zpowGen k (-(m : ℤ)))).act w - repPt D A hcard k)
      atTop (𝓝 0) := by
    refine squeeze_zero_norm' (Eventually.of_forall fun m => ?_) hgeom
    have hfix := hrep_fix m
    have hw_den := (hchi (zpowGen k (-(m : ℤ))) w hw).1
    have hw_chi_sq := (hchi (zpowGen k (-(m : ℤ))) w hw).2
    rw [zpowGen_length] at hw_chi_sq
    have hchi_le : ‖(evalSL2 D A hcard (zpowGen k (-(m : ℤ)))).chi w‖ ≤
        Real.sqrt C₀ * (Real.sqrt ρ) ^ m := by
      have hsq : ‖(evalSL2 D A hcard (zpowGen k (-(m : ℤ)))).chi w‖ ^ 2 ≤
          (Real.sqrt C₀ * (Real.sqrt ρ) ^ m) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hC₀_pos.le, ← pow_mul, mul_comm m 2, pow_mul,
          Real.sq_sqrt hsep.rho_pos.le]
        simpa using hw_chi_sq
      nlinarith [norm_nonneg ((evalSL2 D A hcard (zpowGen k (-(m : ℤ)))).chi w),
        mul_nonneg (Real.sqrt_nonneg C₀) (pow_nonneg (Real.sqrt_nonneg ρ) m)]
    conv_lhs => rw [← hfix.2.1]
    rw [MobiusSL2.act_sub_act _ hw_den hfix.1, norm_mul, norm_mul]
    calc
      ‖w - repPt D A hcard k‖ * ‖(evalSL2 D A hcard (zpowGen k (-(m : ℤ)))).chi w‖ *
          ‖(evalSL2 D A hcard (zpowGen k (-(m : ℤ)))).chi (repPt D A hcard k)‖
          ≤ ‖w - repPt D A hcard k‖ * (Real.sqrt C₀ * (Real.sqrt ρ) ^ m) * 1 := by
            refine mul_le_mul ?_ hfix.2.2 (norm_nonneg _) (by positivity)
            exact mul_le_mul_of_nonneg_left hchi_le (norm_nonneg _)
      _ = ‖w - repPt D A hcard k‖ * Real.sqrt C₀ * (Real.sqrt ρ) ^ m := by ring
  simpa only [sub_add_cancel, zero_add] using hsub.add (tendsto_const_nhds (x := repPt D A hcard k))

/-- The shift quotient `Q_k(w, z) = ω(θ_k w, z) / (χ(θ_k, w) * ω(w, z))`. -/
noncomputable def shiftQuotient {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n))
    (hcard : 2 ≤ A.card) (k : Fin (A.card - 1)) (w z : ℂ) : ℂ :=
  omega_sk D A hcard ((genSL2 D A hcard k).act w) z /
    ((genSL2 D A hcard k).chi w * omega_sk D A hcard w z)

/-- **Step C (Right-Coset Telescoping)**: `Q_k(w, z) * burnsideExpP k z` is independent of `z`. -/
theorem omega_sk_shift_ratio_eq_burnsideExp {n : ℕ} {D : DiskFamily n} {A : Finset (Fin n)}
    {hcard : 2 ≤ A.card} {ρ : ℝ} (hsep : IsSchottkySeparated D A hcard ρ)
    (k : Fin (A.card - 1)) {w z z₀ : ℂ}
    (hw : w ∈ extDomainScaled D A hcard (7 / 8))
    (hθw : (genSL2 D A hcard k).act w ∈ extDomainScaled D A hcard (7 / 8))
    (hz : z ∈ extDomainScaled D A hcard (7 / 8))
    (hz₀ : z₀ ∈ extDomainScaled D A hcard (7 / 8))
    (hz_orb : ∀ γ : SWord (A.card - 1), z ≠ (evalSL2 D A hcard γ).act w)
    (hz₀_orb : ∀ γ : SWord (A.card - 1), z₀ ≠ (evalSL2 D A hcard γ).act w) :
    shiftQuotient D A hcard k w z * burnsideExpP D A hcard k z =
      shiftQuotient D A hcard k w z₀ * burnsideExpP D A hcard k z₀ := by
  set θ := SWord.ofGen (k, true)
  have hθ_eval : evalSL2 D A hcard θ = genSL2 D A hcard k := by simp [θ, evalGen]
  have hden_θw : (genSL2 D A hcard k).denom w ≠ 0 := by
    rw [← hθ_eval]; exact evalSL2_denom_ne_zero_on_extDomainScaled hsep θ hw
  have hact_mul_θ : ∀ γ : SWord (A.card - 1),
      (evalSL2 D A hcard γ).act ((genSL2 D A hcard k).act w) =
        (evalSL2 D A hcard (γ * θ)).act w := fun γ => by
    rw [evalSL2_mul, hθ_eval, MobiusSL2.act_mul _ _ hden_θw]
  have hzw₂ : ∀ γ : SWord (A.card - 1),
      z ≠ (evalSL2 D A hcard γ).act ((genSL2 D A hcard k).act w) := fun γ => by
    rw [hact_mul_θ γ]; exact hz_orb (γ * θ)
  have hz₀w₂ : ∀ γ : SWord (A.card - 1),
      z₀ ≠ (evalSL2 D A hcard γ).act ((genSL2 D A hcard k).act w) := fun γ => by
    rw [hact_mul_θ γ]; exact hz₀_orb (γ * θ)
  have hcr := omega_sk_crossRatio_eq_tprod hsep hz hz₀ hw hθw hzw₂ hz₀_orb
  have hsum_cr := summable_crFactor_sub_one hsep hz hz₀ hw hθw hzw₂ hz₀_orb
  -- Reindex `SWord` via `cosetZEquiv` and apply Fubini (`tprod_prod_of_summable_sub_one`)
  let F : RightCosetRep (A.card - 1) k × ℤ → ℂ := fun p =>
    crFactor D A hcard z z₀ w ((genSL2 D A hcard k).act w) (cosetZEquiv (A.card - 1) k p)
  have hsum_F : Summable (fun p => ‖F p - 1‖) :=
    hsum_cr.comp_injective (cosetZEquiv (A.card - 1) k).injective
  have hne_F : ∀ p, F p ≠ 0 := fun p => by
    simp only [F, crFactor]
    exact div_ne_zero
      (mul_ne_zero (sub_ne_zero.mpr (hz_orb _)) (sub_ne_zero.mpr (hz₀w₂ _)))
      (mul_ne_zero (sub_ne_zero.mpr (hzw₂ _)) (sub_ne_zero.mpr (hz₀_orb _)))
  have hrhs_fub :
      (∏' γ : SWord (A.card - 1), crFactor D A hcard z z₀ w ((genSL2 D A hcard k).act w) γ) =
        ∏' η : RightCosetRep (A.card - 1) k, ∏' m : ℤ, F (η, m) := by
    rw [← tprod_reindex (cosetZEquiv (A.card - 1) k)]
    exact tprod_prod_of_summable_sub_one hsum_F hne_F
  -- Evaluate the inner `ℤ`-product for each `η : RightCosetRep` by telescoping
  have hinner : ∀ η : RightCosetRep (A.card - 1) k,
      (∏' m : ℤ, F (η, m)) =
        burnsideFactor D A hcard k z η / burnsideFactor D A hcard k z₀ η := by
    intro η
    have hmul_m : Multipliable (fun m : ℤ => F (η, m)) :=
      multipliable_of_summable_sub_one (hsum_F.comp_injective (Prod.mk_right_injective η))
    have hlim_prod := tendsto_tprod_int_Icc hmul_m
    let p : ℤ → ℂ := fun m => (evalSL2 D A hcard (η.1 * zpowGen k m)).act w
    have hp_next : ∀ m : ℤ, (evalSL2 D A hcard (η.1 * zpowGen k m)).act ((genSL2 D A hcard k).act w) =
        p (m + 1) := fun m => by
      simp only [p, hact_mul_θ, mul_assoc, zpowGen, θ]
      congr 2; rw [zpow_add_one]
    have hF_eq : ∀ m : ℤ, F (η, m) = ((z - p m) / (z - p (m + 1))) * ((z₀ - p (m + 1)) / (z₀ - p m)) := by
      intro m
      change crFactor D A hcard z z₀ w ((genSL2 D A hcard k).act w) (η.1 * zpowGen k m) = _
      simp only [crFactor, hp_next m]
      change ((z - p m) * (z₀ - p (m + 1))) / ((z - p (m + 1)) * (z₀ - p m)) = _
      exact (div_mul_div_comm (z - p m) (z - p (m + 1)) (z₀ - p (m + 1)) (z₀ - p m)).symm
    have hpz_ne : ∀ m : ℤ, z - p m ≠ 0 := fun m => sub_ne_zero.mpr (hz_orb _)
    have hpz₀_ne : ∀ m : ℤ, z₀ - p m ≠ 0 := fun m => sub_ne_zero.mpr (hz₀_orb _)
    have htel : ∀ M : ℕ, (∏ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), F (η, m)) =
        ((z - p (-(M : ℤ))) / (z - p ((M : ℤ) + 1))) *
          ((z₀ - p ((M : ℤ) + 1)) / (z₀ - p (-(M : ℤ)))) := by
      intro M
      simp_rw [hF_eq]
      rw [Finset.prod_mul_distrib, prod_Icc_telescope hpz_ne M]
      have h2 : (∏ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), (z₀ - p (m + 1)) / (z₀ - p m)) =
          (z₀ - p ((M : ℤ) + 1)) / (z₀ - p (-(M : ℤ))) := by
        have hinv := prod_Icc_telescope hpz₀_ne M
        have hrew : (∏ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), (z₀ - p (m + 1)) / (z₀ - p m)) =
            (∏ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), (z₀ - p m) / (z₀ - p (m + 1)))⁻¹ := by
          rw [← Finset.prod_inv_distrib]
          congr 1; funext m; rw [inv_div]
        rw [hrew, hinv, inv_div]
      rw [h2]
    have hη_den := evalSL2_denom_repPt_attPt_ne_zero_of_coset D A hcard k η
    have hp_pos_lim : Tendsto (fun M : ℕ => p ((M : ℤ) + 1)) atTop
        (𝓝 ((evalSL2 D A hcard η.1).act (attPt D A hcard k))) := by
      have h1 : Tendsto (fun M : ℕ => (evalSL2 D A hcard (zpowGen k ((M + 1 : ℕ) : ℤ))).act w)
          atTop (𝓝 (attPt D A hcard k)) :=
        (tendsto_evalSL2_zpow_pos hsep k hw).comp (tendsto_add_atTop_nat 1)
      have hcont : ContinuousAt (fun u : ℂ => (evalSL2 D A hcard η.1).act u) (attPt D A hcard k) :=
        (MobiusSL2.hasDerivAt_act _ hη_den.2).continuousAt
      refine (hcont.tendsto.comp h1).congr fun M => ?_
      dsimp only [Function.comp_apply, p]
      rw [Nat.cast_add, Nat.cast_one, evalSL2_mul,
        MobiusSL2.act_mul _ _ (evalSL2_denom_ne_zero_on_extDomainScaled hsep _ hw)]
    have hp_neg_lim : Tendsto (fun M : ℕ => p (-(M : ℤ))) atTop
        (𝓝 ((evalSL2 D A hcard η.1).act (repPt D A hcard k))) := by
      have h1 := tendsto_evalSL2_zpow_neg hsep k hw
      have hcont : ContinuousAt (fun u : ℂ => (evalSL2 D A hcard η.1).act u) (repPt D A hcard k) :=
        (MobiusSL2.hasDerivAt_act _ hη_den.1).continuousAt
      refine (hcont.tendsto.comp h1).congr fun M => ?_
      dsimp only [Function.comp_apply, p]
      rw [evalSL2_mul, MobiusSL2.act_mul _ _ (evalSL2_denom_ne_zero_on_extDomainScaled hsep _ hw)]
    have hpoles_z := ne_poles_of_mem_extDomainScaled hsep k η (extDomainScaled_78_subset_34 D A hcard hz)
    have hpoles_z₀ := ne_poles_of_mem_extDomainScaled hsep k η (extDomainScaled_78_subset_34 D A hcard hz₀)
    have hlim_tel : Tendsto (fun M : ℕ => ∏ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), F (η, m))
        atTop (𝓝 (burnsideFactor D A hcard k z η / burnsideFactor D A hcard k z₀ η)) := by
      simp_rw [htel]
      have hlim1 : Tendsto (fun M : ℕ => (z - p (-(M : ℤ))) / (z - p ((M : ℤ) + 1))) atTop
          (𝓝 ((z - (evalSL2 D A hcard η.1).act (repPt D A hcard k)) /
            (z - (evalSL2 D A hcard η.1).act (attPt D A hcard k)))) :=
        (tendsto_const_nhds.sub hp_neg_lim).div (tendsto_const_nhds.sub hp_pos_lim)
          (sub_ne_zero.mpr hpoles_z.2)
      have hlim2 : Tendsto (fun M : ℕ => (z₀ - p ((M : ℤ) + 1)) / (z₀ - p (-(M : ℤ)))) atTop
          (𝓝 ((z₀ - (evalSL2 D A hcard η.1).act (attPt D A hcard k)) /
            (z₀ - (evalSL2 D A hcard η.1).act (repPt D A hcard k)))) :=
        (tendsto_const_nhds.sub hp_pos_lim).div (tendsto_const_nhds.sub hp_neg_lim)
          (sub_ne_zero.mpr hpoles_z₀.1)
      have hlim12 := hlim1.mul hlim2
      have heq_lim :
          ((z - (evalSL2 D A hcard η.1).act (repPt D A hcard k)) /
            (z - (evalSL2 D A hcard η.1).act (attPt D A hcard k))) *
          ((z₀ - (evalSL2 D A hcard η.1).act (attPt D A hcard k)) /
            (z₀ - (evalSL2 D A hcard η.1).act (repPt D A hcard k))) =
          burnsideFactor D A hcard k z η / burnsideFactor D A hcard k z₀ η := by
        simp only [burnsideFactor, div_div_eq_mul_div]
        ring
      rwa [heq_lim] at hlim12
    exact tendsto_nhds_unique hlim_prod hlim_tel
  have hburn_eq :
      (∏' η : RightCosetRep (A.card - 1) k, ∏' m : ℤ, F (η, m)) =
        burnsideExpP D A hcard k z / burnsideExpP D A hcard k z₀ := by
    simp_rw [hinner]
    exact tprod_div_distrib
      (multipliable_of_summable_sub_one (summable_burnsideFactor_sub_one hsep k
        (extDomainScaled_78_subset_34 D A hcard hz)))
      (multipliable_of_summable_sub_one (summable_burnsideFactor_sub_one hsep k
        (extDomainScaled_78_subset_34 D A hcard hz₀)))
      (burnsideExpP_ne_zero hsep k (extDomainScaled_78_subset_34 D A hcard hz₀))
  have hfull : (omega_sk D A hcard z w * omega_sk D A hcard z₀ ((genSL2 D A hcard k).act w)) /
      (omega_sk D A hcard z ((genSL2 D A hcard k).act w) * omega_sk D A hcard z₀ w) =
      burnsideExpP D A hcard k z / burnsideExpP D A hcard k z₀ := by
    rw [hcr, hrhs_fub, hburn_eq]
  -- Simplify LHS to `shiftQuotient k w z₀ / shiftQuotient k w z`
  have hchi_ne : (genSL2 D A hcard k).chi w ≠ 0 := inv_ne_zero hden_θw
  have hne_wz : omega_sk D A hcard w z ≠ 0 := by
    rw [omega_sk_skew]
    exact neg_ne_zero.mpr (omega_sk_ne_zero hsep hz hw (by simpa using hz_orb 1) (fun γ _ => hz_orb γ))
  have hne_wz₀ : omega_sk D A hcard w z₀ ≠ 0 := by
    rw [omega_sk_skew]
    exact neg_ne_zero.mpr (omega_sk_ne_zero hsep hz₀ hw (by simpa using hz₀_orb 1) (fun γ _ => hz₀_orb γ))
  have hne_θwz : omega_sk D A hcard ((genSL2 D A hcard k).act w) z ≠ 0 := by
    rw [omega_sk_skew]
    exact neg_ne_zero.mpr (omega_sk_ne_zero hsep hz hθw (by simpa using hzw₂ 1) (fun γ _ => hzw₂ γ))
  have hne_bz₀ : burnsideExpP D A hcard k z₀ ≠ 0 :=
    burnsideExpP_ne_zero hsep k (extDomainScaled_78_subset_34 D A hcard hz₀)
  rw [omega_sk_skew D A hcard w z, omega_sk_skew D A hcard ((genSL2 D A hcard k).act w) z₀,
    omega_sk_skew D A hcard ((genSL2 D A hcard k).act w) z, omega_sk_skew D A hcard w z₀] at hfull
  simp only [shiftQuotient]
  have hne_lhs_den : omega_sk D A hcard ((genSL2 D A hcard k).act w) z * omega_sk D A hcard w z₀ ≠ 0 :=
    mul_ne_zero hne_θwz hne_wz₀
  have hfull' : (omega_sk D A hcard w z * omega_sk D A hcard ((genSL2 D A hcard k).act w) z₀) /
      (omega_sk D A hcard ((genSL2 D A hcard k).act w) z * omega_sk D A hcard w z₀) =
      burnsideExpP D A hcard k z / burnsideExpP D A hcard k z₀ := by
    simpa only [neg_mul, mul_neg, neg_neg] using hfull
  rw [div_eq_div_iff hne_lhs_den hne_bz₀] at hfull'
  field_simp [hchi_ne, hne_wz, hne_wz₀]
  linear_combination -hfull'


/-! ### Section 4C: Step D1–D2 — Asymptotic Evaluation, Orbit Avoidance, and `s² = μ_k` -/

/-- For any `w, z ∈ extDomainScaled (7/8)`, there exists `r > 0` such that `ball z r ⊆ extDomainScaled (7/8)`
and every `u ∈ ball z r \ {z}` avoids the entire `Γ`-orbit of `w`. -/
lemma exists_punctured_ball_avoiding_orbit {n : ℕ} {D : DiskFamily n} {A : Finset (Fin n)}
    {hcard : 2 ≤ A.card} {ρ : ℝ} (hsep : IsSchottkySeparated D A hcard ρ)
    {w z : ℂ} (hw : w ∈ extDomainScaled D A hcard (7 / 8))
    (hz : z ∈ extDomainScaled D A hcard (7 / 8)) :
    ∃ r : ℝ, 0 < r ∧ ball z r ⊆ extDomainScaled D A hcard (7 / 8) ∧
      ∀ u ∈ ball z r, u ≠ z → ∀ γ : SWord (A.card - 1), u ≠ (evalSL2 D A hcard γ).act w := by
  obtain ⟨r₀, hr₀_pos, hr₀_sub⟩ := Metric.isOpen_iff.mp (isOpen_extDomainScaled D A hcard (7 / 8)) z hz
  let F2 : Finset (SWord (A.card - 1)) :=
    SWord.wordsOfLength (A.card - 1) 0 ∪ SWord.wordsOfLength (A.card - 1) 1 ∪
      SWord.wordsOfLength (A.card - 1) 2
  classical
  let F' : Finset (SWord (A.card - 1)) := F2.filter (fun γ => (evalSL2 D A hcard γ).act w ≠ z)
  have hlen3_not : ∀ (γ : SWord (A.card - 1)), 3 ≤ γ.length →
      (evalSL2 D A hcard γ).act w ∉ extDomainScaled D A hcard (7 / 8) := by
    intro γ hlen3 hmem
    have hγ : γ ≠ 1 := fun h => by simp [h] at hlen3
    have hnil : γ.1 ≠ [] := fun h => hγ ((SWord.eq_one_iff_val_nil γ).mpr h)
    obtain ⟨s₁, hhead⟩ := Option.ne_none_iff_exists'.mp (List.head?_eq_none_iff.not.mpr hnil)
    have h34 := evalSL2_act_mem_scaled_of_length_ge_three hsep hhead hlen3 hw
    apply hmem
    exact mem_iUnion.mpr ⟨s₁, closedBall_subset_closedBall (by nlinarith [schottkyRadius_pos D A hcard s₁]) h34⟩
  by_cases hne : F'.Nonempty
  · let r₁ : ℝ := F'.inf' hne (fun γ => dist ((evalSL2 D A hcard γ).act w) z)
    have hr₁_pos : 0 < r₁ := by
      rw [Finset.lt_inf'_iff]; intro γ hγ
      simp only [F', Finset.mem_filter] at hγ
      exact dist_pos.mpr hγ.2
    refine ⟨min r₀ r₁, lt_min hr₀_pos hr₁_pos, (ball_subset_ball (min_le_left _ _)).trans hr₀_sub,
      fun u hu huz γ huγ => ?_⟩
    by_cases hlen3 : 3 ≤ γ.length
    · exact hlen3_not γ hlen3 (huγ ▸ hr₀_sub (ball_subset_ball (min_le_left _ _) hu))
    · have hmemF2 : γ ∈ F2 := by
        simp only [F2, Finset.mem_union, SWord.mem_wordsOfLength_iff]; omega
      have hmemF' : γ ∈ F' := Finset.mem_filter.mpr ⟨hmemF2, huγ ▸ huz⟩
      have hle : r₁ ≤ dist ((evalSL2 D A hcard γ).act w) z :=
        Finset.inf'_le (f := fun γ => dist ((evalSL2 D A hcard γ).act w) z) hmemF'
      rw [mem_ball] at hu
      have hlt : dist u z < r₁ := lt_of_lt_of_le hu (min_le_right _ _)
      rw [huγ] at hlt
      linarith
  · refine ⟨r₀, hr₀_pos, hr₀_sub, fun u hu huz γ huγ => ?_⟩
    by_cases hlen3 : 3 ≤ γ.length
    · exact hlen3_not γ hlen3 (huγ ▸ hr₀_sub hu)
    · have hmemF2 : γ ∈ F2 := by
        simp only [F2, Finset.mem_union, SWord.mem_wordsOfLength_iff]; omega
      have hnotF' : γ ∉ F' := fun h => hne ⟨γ, h⟩
      simp only [F', Finset.mem_filter, hmemF2, true_and, not_not] at hnotF'
      exact huz (huγ.trans hnotF')

/-- Any open subset `U ⊆ extDomainScaled (7/8)` containing `w₀` contains a point avoiding the
`Γ`-orbits of any two points `w₁, w₂ ∈ extDomainScaled (7/8)`. -/
lemma exists_point_avoiding_two_orbits {n : ℕ} {D : DiskFamily n} {A : Finset (Fin n)}
    {hcard : 2 ≤ A.card} {ρ : ℝ} (hsep : IsSchottkySeparated D A hcard ρ)
    {U : Set ℂ} (hU_open : IsOpen U) (hU_sub : U ⊆ extDomainScaled D A hcard (7 / 8))
    {w₀ w₁ w₂ : ℂ} (hw₀ : w₀ ∈ U)
    (hw₁ : w₁ ∈ extDomainScaled D A hcard (7 / 8))
    (hw₂ : w₂ ∈ extDomainScaled D A hcard (7 / 8)) :
    ∃ z ∈ U, (∀ γ : SWord (A.card - 1), z ≠ (evalSL2 D A hcard γ).act w₁) ∧
      (∀ γ : SWord (A.card - 1), z ≠ (evalSL2 D A hcard γ).act w₂) := by
  obtain ⟨r₀, hr₀_pos, hr₀_sub⟩ := Metric.isOpen_iff.mp hU_open w₀ hw₀
  obtain ⟨r₁, hr₁_pos, _, h1⟩ := exists_punctured_ball_avoiding_orbit hsep hw₁ (hU_sub hw₀)
  obtain ⟨r₂, hr₂_pos, _, h2⟩ := exists_punctured_ball_avoiding_orbit hsep hw₂ (hU_sub hw₀)
  let r : ℝ := min r₀ (min r₁ r₂)
  have hr_pos : 0 < r := lt_min hr₀_pos (lt_min hr₁_pos hr₂_pos)
  let z : ℂ := w₀ + ((r / 2 : ℝ) : ℂ)
  have hdist : dist z w₀ = r / 2 := by
    simp only [z, dist_eq_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_of_nonneg (half_pos hr_pos).le]
  have hz_ne : z ≠ w₀ := by
    intro h; rw [h, dist_self] at hdist; linarith
  have hz_ball : z ∈ ball w₀ r := by rw [mem_ball, hdist]; linarith
  exact ⟨z, hr₀_sub (ball_subset_ball (min_le_left _ _) hz_ball),
    h1 z (ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)) hz_ball) hz_ne,
    h2 z (ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _)) hz_ball) hz_ne⟩

/-- Letting `z₀ → ∞` in Step C and extending by continuity across the finite orbit intersection
yields the exact global identity `ω(θ_k w, z) * P_k(z) * ω_∞(w) = ω_∞(θ_k w) * ω(w, z)` for
ALL `z ∈ extDomainScaled (7/8)`. -/
theorem omega_sk_shift_eq_omega_inf_ratio {n : ℕ} {D : DiskFamily n} {A : Finset (Fin n)}
    {hcard : 2 ≤ A.card} {ρ : ℝ} (hsep : IsSchottkySeparated D A hcard ρ)
    (k : Fin (A.card - 1)) {w z : ℂ}
    (hw : w ∈ extDomainScaled D A hcard (7 / 8))
    (hθw : (genSL2 D A hcard k).act w ∈ extDomainScaled D A hcard (7 / 8))
    (hz : z ∈ extDomainScaled D A hcard (7 / 8)) :
    omega_sk D A hcard ((genSL2 D A hcard k).act w) z * burnsideExpP D A hcard k z *
        omega_inf_sk D A hcard w =
      omega_inf_sk D A hcard ((genSL2 D A hcard k).act w) * omega_sk D A hcard w z := by
  have hden_θw : (genSL2 D A hcard k).denom w ≠ 0 := by
    have hθ : evalSL2 D A hcard (SWord.ofGen (k, true)) = genSL2 D A hcard k := by simp [evalGen]
    rw [← hθ]; exact evalSL2_denom_ne_zero_on_extDomainScaled hsep _ hw
  have hchi_ne : (genSL2 D A hcard k).chi w ≠ 0 := inv_ne_zero hden_θw
  have hinf_w_ne : omega_inf_sk D A hcard w ≠ 0 := omega_inf_sk_ne_zero hsep hw
  -- First prove the identity for every `u ∈ extDomainScaled (7/8)` avoiding the `Γ`-orbit of `w`
  have hoff : ∀ u ∈ extDomainScaled D A hcard (7 / 8),
      (∀ γ : SWord (A.card - 1), u ≠ (evalSL2 D A hcard γ).act w) →
      omega_sk D A hcard ((genSL2 D A hcard k).act w) u * burnsideExpP D A hcard k u *
          omega_inf_sk D A hcard w =
        omega_inf_sk D A hcard ((genSL2 D A hcard k).act w) * omega_sk D A hcard w u := by
    intro u hu hu_orb
    obtain ⟨M_disk, hM_pos, hdisk⟩ := exists_schottkyDisks_bound D A hcard
    let F2 : Finset (SWord (A.card - 1)) :=
      SWord.wordsOfLength (A.card - 1) 0 ∪ SWord.wordsOfLength (A.card - 1) 1 ∪
        SWord.wordsOfLength (A.card - 1) 2
    have hF2_ne : F2.Nonempty := ⟨1, Finset.mem_union_left _ (Finset.mem_union_left _
      ((SWord.mem_wordsOfLength_iff 0 1).mpr rfl))⟩
    let R_orb : ℝ := max (2 * M_disk + 2) (F2.sup' hF2_ne (fun γ => ‖(evalSL2 D A hcard γ).act w‖) + 1)
    have hlim_rhs : Tendsto (fun z₀ : ℂ =>
        shiftQuotient D A hcard k w z₀ * burnsideExpP D A hcard k z₀)
        (cocompact ℂ) (𝓝 (omega_inf_sk D A hcard ((genSL2 D A hcard k).act w) /
          ((genSL2 D A hcard k).chi w * omega_inf_sk D A hcard w))) := by
      have hnum := omega_sk_asymptotic hsep hθw
      have hden := (omega_sk_asymptotic hsep hw).const_mul ((genSL2 D A hcard k).chi w)
      have hq : Tendsto (fun z₀ : ℂ => (omega_sk D A hcard z₀ ((genSL2 D A hcard k).act w) / z₀) /
            ((genSL2 D A hcard k).chi w * (omega_sk D A hcard z₀ w / z₀)))
          (cocompact ℂ) (𝓝 (omega_inf_sk D A hcard ((genSL2 D A hcard k).act w) /
            ((genSL2 D A hcard k).chi w * omega_inf_sk D A hcard w))) :=
        hnum.div hden (mul_ne_zero hchi_ne hinf_w_ne)
      have hmul := hq.mul (tendsto_burnsideExpP_cocompact hsep k)
      rw [mul_one] at hmul
      refine hmul.congr' ?_
      filter_upwards [tendsto_norm_cocompact_atTop.eventually (eventually_gt_atTop (1 : ℝ))] with z₀ hz₀
      have hz₀_ne : z₀ ≠ 0 := norm_ne_zero_iff.mp (by linarith)
      simp only [shiftQuotient]
      rw [omega_sk_skew D A hcard ((genSL2 D A hcard k).act w) z₀, omega_sk_skew D A hcard w z₀]
      congr 1
      field_simp [hz₀_ne]
    have hlim_const : Tendsto (fun z₀ : ℂ =>
        shiftQuotient D A hcard k w z₀ * burnsideExpP D A hcard k z₀)
        (cocompact ℂ) (𝓝 (shiftQuotient D A hcard k w u * burnsideExpP D A hcard k u)) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [tendsto_norm_cocompact_atTop.eventually
        (eventually_gt_atTop R_orb)] with z₀ hz₀
      have hz₀_big : 2 * M_disk + 2 < ‖z₀‖ := lt_of_le_of_lt (le_max_left _ _) hz₀
      have hz₀_extDomain : z₀ ∈ extDomain D A hcard := by
        intro hmem; simp only [mem_iUnion] at hmem
        rcases hmem with ⟨s, hs⟩; linarith [hdisk s z₀ hs]
      have hz₀_ext : z₀ ∈ extDomainScaled D A hcard (7 / 8) :=
        extDomain_subset_extDomainScaled D A hcard (by norm_num) hz₀_extDomain
      have hz₀_orb : ∀ γ : SWord (A.card - 1), z₀ ≠ (evalSL2 D A hcard γ).act w := by
        intro γ heq
        by_cases hlen3 : 3 ≤ γ.length
        · have hγ : γ ≠ 1 := fun h => by simp [h] at hlen3
          have hnil : γ.1 ≠ [] := fun h => hγ ((SWord.eq_one_iff_val_nil γ).mpr h)
          obtain ⟨s₁, hhead⟩ := Option.ne_none_iff_exists'.mp (List.head?_eq_none_iff.not.mpr hnil)
          have h34 := evalSL2_act_mem_scaled_of_length_ge_three hsep hhead hlen3 hw
          have hle := hdisk s₁ _ (closedBall_subset_closedBall
            (by nlinarith [schottkyRadius_pos D A hcard s₁]) h34)
          rw [← heq] at hle; linarith
        · have hmemF2 : γ ∈ F2 := by
            simp only [F2, Finset.mem_union, SWord.mem_wordsOfLength_iff]; omega
          have hle : ‖(evalSL2 D A hcard γ).act w‖ ≤ F2.sup' hF2_ne (fun γ => ‖(evalSL2 D A hcard γ).act w‖) :=
            Finset.le_sup' (f := fun γ => ‖(evalSL2 D A hcard γ).act w‖) hmemF2
          have hgt : F2.sup' hF2_ne (fun γ => ‖(evalSL2 D A hcard γ).act w‖) + 1 < ‖z₀‖ :=
            lt_of_le_of_lt (le_max_right _ _) hz₀
          rw [← heq] at hle; linarith
      exact omega_sk_shift_ratio_eq_burnsideExp hsep k hw hθw hu hz₀_ext hu_orb hz₀_orb
    have hEq := tendsto_nhds_unique hlim_const hlim_rhs
    simp only [shiftQuotient] at hEq
    have hne_wu : omega_sk D A hcard w u ≠ 0 := by
      rw [omega_sk_skew]
      exact neg_ne_zero.mpr (omega_sk_ne_zero hsep hu hw (by simpa using hu_orb 1) (fun γ _ => hu_orb γ))
    have h1 : omega_sk D A hcard ((genSL2 D A hcard k).act w) u * burnsideExpP D A hcard k u /
        ((genSL2 D A hcard k).chi w * omega_sk D A hcard w u) =
        omega_inf_sk D A hcard ((genSL2 D A hcard k).act w) /
          ((genSL2 D A hcard k).chi w * omega_inf_sk D A hcard w) := by
      simpa only [div_mul_eq_mul_div] using hEq
    rw [div_eq_div_iff (mul_ne_zero hchi_ne hne_wu) (mul_ne_zero hchi_ne hinf_w_ne)] at h1
    have h2 : (genSL2 D A hcard k).chi w *
        (omega_sk D A hcard ((genSL2 D A hcard k).act w) u * burnsideExpP D A hcard k u *
          omega_inf_sk D A hcard w) =
        (genSL2 D A hcard k).chi w *
          (omega_inf_sk D A hcard ((genSL2 D A hcard k).act w) * omega_sk D A hcard w u) := by
      linear_combination h1
    exact mul_left_cancel₀ hchi_ne h2
  -- Extend from punctured ball around `z` to `z` by continuity
  obtain ⟨r, hr_pos, hr_sub, havoid⟩ := exists_punctured_ball_avoiding_orbit hsep hw hz
  let seq : ℕ → ℂ := fun m => z + ((r / ((m : ℝ) + 2) : ℝ) : ℂ)
  have hseq_tendsto : Tendsto seq atTop (𝓝 z) := by
    have h0 : Tendsto (fun m : ℕ => ((r / ((m : ℝ) + 2) : ℝ) : ℂ)) atTop (𝓝 0) := by
      have hr0 : Tendsto (fun m : ℕ => r / ((m : ℝ) + 2)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have h := (Complex.continuous_ofReal.tendsto 0).comp hr0
      rw [Complex.ofReal_zero] at h
      exact h
    simpa only [seq, add_zero] using (tendsto_const_nhds (x := z)).add h0
  have hseq_eq : ∀ m : ℕ,
      omega_sk D A hcard ((genSL2 D A hcard k).act w) (seq m) * burnsideExpP D A hcard k (seq m) *
          omega_inf_sk D A hcard w =
        omega_inf_sk D A hcard ((genSL2 D A hcard k).act w) * omega_sk D A hcard w (seq m) := by
    intro m
    have hm_pos : (0 : ℝ) < (m : ℝ) + 2 := by positivity
    have hdist : dist (seq m) z = r / ((m : ℝ) + 2) := by
      simp only [seq, dist_eq_norm, add_sub_cancel_left, Complex.norm_real,
        Real.norm_of_nonneg (div_pos hr_pos hm_pos).le]
    have hlt : r / ((m : ℝ) + 2) < r := div_lt_self hr_pos (by linarith [Nat.cast_nonneg (α := ℝ) m])
    have hmem_ball : seq m ∈ ball z r := by rw [mem_ball, hdist]; exact hlt
    have hne_z : seq m ≠ z := by intro h; rw [h, dist_self] at hdist; linarith [div_pos hr_pos hm_pos]
    exact hoff (seq m) (hr_sub hmem_ball) (havoid (seq m) hmem_ball hne_z)
  have hcont_om : ∀ v ∈ extDomainScaled D A hcard (7 / 8),
      ContinuousAt (fun u : ℂ => omega_sk D A hcard v u) z := by
    intro v hv
    have h1 : ContinuousAt (fun u : ℂ => -omega_sk D A hcard u v) z :=
      ((omega_sk_diff hsep hv).differentiableAt
        ((isOpen_extDomainScaled D A hcard (7 / 8)).mem_nhds hz)).continuousAt.neg
    exact h1.congr (Eventually.of_forall fun u => by dsimp only; rw [omega_sk_skew D A hcard u v])
  have hcont_burn : ContinuousAt (burnsideExpP D A hcard k) z :=
    ((burnsideExpP_diff hsep k).differentiableAt
      ((isOpen_extDomainScaled D A hcard (3 / 4)).mem_nhds
        (extDomainScaled_78_subset_34 D A hcard hz))).continuousAt
  have hlim_L : Tendsto (fun m : ℕ =>
      omega_sk D A hcard ((genSL2 D A hcard k).act w) (seq m) * burnsideExpP D A hcard k (seq m) *
        omega_inf_sk D A hcard w) atTop
      (𝓝 (omega_sk D A hcard ((genSL2 D A hcard k).act w) z * burnsideExpP D A hcard k z *
        omega_inf_sk D A hcard w)) :=
    (((hcont_om _ hθw).mul hcont_burn).mul continuousAt_const).tendsto.comp hseq_tendsto
  have hlim_R : Tendsto (fun m : ℕ =>
      omega_inf_sk D A hcard ((genSL2 D A hcard k).act w) * omega_sk D A hcard w (seq m)) atTop
      (𝓝 (omega_inf_sk D A hcard ((genSL2 D A hcard k).act w) * omega_sk D A hcard w z)) :=
    (continuousAt_const.mul (hcont_om w hw)).tendsto.comp hseq_tendsto
  have hlim_L' : Tendsto (fun m : ℕ =>
      omega_inf_sk D A hcard ((genSL2 D A hcard k).act w) * omega_sk D A hcard w (seq m)) atTop
      (𝓝 (omega_sk D A hcard ((genSL2 D A hcard k).act w) z * burnsideExpP D A hcard k z *
        omega_inf_sk D A hcard w)) :=
    hlim_L.congr hseq_eq
  exact tendsto_nhds_unique hlim_L' hlim_R

/-- **Step D.1**: `Q_k(w, θ_k z) * Q_k(z, w) = 1` from conjugation invariance and skew-symmetry. -/
lemma shiftQuotient_mul_symm {n : ℕ} {D : DiskFamily n} {A : Finset (Fin n)}
    {hcard : 2 ≤ A.card} {ρ : ℝ} (hsep : IsSchottkySeparated D A hcard ρ)
    (k : Fin (A.card - 1)) {w z : ℂ}
    (hw : w ∈ extDomainScaled D A hcard (7 / 8))
    (hθw : (genSL2 D A hcard k).act w ∈ extDomainScaled D A hcard (7 / 8))
    (hz : z ∈ extDomainScaled D A hcard (7 / 8))
    (hθz : (genSL2 D A hcard k).act z ∈ extDomainScaled D A hcard (7 / 8))
    (hwz_ne : omega_sk D A hcard w z ≠ 0)
    (hθzw_ne : omega_sk D A hcard ((genSL2 D A hcard k).act z) w ≠ 0) :
    shiftQuotient D A hcard k w ((genSL2 D A hcard k).act z) *
      shiftQuotient D A hcard k z w = 1 := by
  set θ := SWord.ofGen (k, true)
  have hθ_eval : evalSL2 D A hcard θ = genSL2 D A hcard k := by simp [θ, evalGen]
  have hconj := omega_sk_conj_invariance hsep θ hw hz (by simpa [hθ_eval] using hθw)
    (by simpa [hθ_eval] using hθz)
  rw [hθ_eval] at hconj
  have hchi_w : (genSL2 D A hcard k).chi w ≠ 0 :=
    inv_ne_zero (by rw [← hθ_eval]; exact evalSL2_denom_ne_zero_on_extDomainScaled hsep θ hw)
  have hchi_z : (genSL2 D A hcard k).chi z ≠ 0 :=
    inv_ne_zero (by rw [← hθ_eval]; exact evalSL2_denom_ne_zero_on_extDomainScaled hsep θ hz)
  simp only [shiftQuotient]
  rw [hconj, omega_sk_skew D A hcard ((genSL2 D A hcard k).act z) w,
    omega_sk_skew D A hcard w z]
  field_simp [hchi_w, hchi_z, hwz_ne, hθzw_ne]

/-- **Step D.2**: Assuming `burnsideExpP k (θ_k z) = μ_k * burnsideExpP k z`, there exists a
global constant `s : ℂ` with `s ^ 2 = μ_k` governing the `θ_k`-transformation of both
`omega_inf_sk` and `omega_sk`. -/
theorem omega_inf_sk_shift_sq_const {n : ℕ} {D : DiskFamily n} {A : Finset (Fin n)}
    {hcard : 2 ≤ A.card} {ρ : ℝ} (hsep : IsSchottkySeparated D A hcard ρ)
    (k : Fin (A.card - 1)) {μ_k : ℝ} (hμ_pos : 0 < μ_k)
    (hμ : ∀ z : ℂ, z ∈ extDomainScaled D A hcard (7 / 8) →
      (genSL2 D A hcard k).act z ∈ extDomainScaled D A hcard (7 / 8) →
      burnsideExpP D A hcard k ((genSL2 D A hcard k).act z) =
        (μ_k : ℂ) * burnsideExpP D A hcard k z) :
    ∃ s : ℂ, s ^ 2 = (μ_k : ℂ) ∧
      (∀ ζ : ℂ, ζ ∈ extDomainScaled D A hcard (7 / 8) →
        (genSL2 D A hcard k).act ζ ∈ extDomainScaled D A hcard (7 / 8) →
        omega_inf_sk D A hcard ((genSL2 D A hcard k).act ζ) =
          (genSL2 D A hcard k).chi ζ * s * burnsideExpP D A hcard k ζ * omega_inf_sk D A hcard ζ) ∧
      (∀ ζ w : ℂ, ζ ∈ extDomainScaled D A hcard (7 / 8) →
        (genSL2 D A hcard k).act ζ ∈ extDomainScaled D A hcard (7 / 8) →
        w ∈ extDomainScaled D A hcard (7 / 8) →
        omega_sk D A hcard ((genSL2 D A hcard k).act ζ) w =
          (genSL2 D A hcard k).chi ζ * s *
            (burnsideExpP D A hcard k ζ / burnsideExpP D A hcard k w) *
            omega_sk D A hcard ζ w) := by
  let U : Set ℂ := { u : ℂ | u ∈ extDomainScaled D A hcard (7 / 8) ∧
    (genSL2 D A hcard k).act u ∈ extDomainScaled D A hcard (7 / 8) }
  have hU_open : IsOpen U := by
    have hcont : ContinuousOn (fun u : ℂ => (genSL2 D A hcard k).act u)
        (extDomainScaled D A hcard (7 / 8)) := by
      intro u hu
      have hden : (genSL2 D A hcard k).denom u ≠ 0 := by
        have hθ : evalSL2 D A hcard (SWord.ofGen (k, true)) = genSL2 D A hcard k := by simp [evalGen]
        rw [← hθ]; exact evalSL2_denom_ne_zero_on_extDomainScaled hsep _ hu
      exact (MobiusSL2.hasDerivAt_act _ hden).continuousAt.continuousWithinAt
    exact hcont.isOpen_inter_preimage (isOpen_extDomainScaled D A hcard (7 / 8))
      (isOpen_extDomainScaled D A hcard (7 / 8))
  have hU_sub : U ⊆ extDomainScaled D A hcard (7 / 8) := fun _ hu => hu.1
  let s_fun : ℂ → ℂ := fun w =>
    omega_inf_sk D A hcard ((genSL2 D A hcard k).act w) /
      ((genSL2 D A hcard k).chi w * burnsideExpP D A hcard k w * omega_inf_sk D A hcard w)
  have hprod_eq : ∀ w ∈ U, ∀ z ∈ U,
      (∀ γ : SWord (A.card - 1), z ≠ (evalSL2 D A hcard γ).act w) →
      s_fun w * s_fun z = (μ_k : ℂ) := by
    intro w hw z hz hz_orb
    set θ := SWord.ofGen (k, true)
    have hθ_eval : evalSL2 D A hcard θ = genSL2 D A hcard k := by simp [θ, evalGen]
    have hchi_w : (genSL2 D A hcard k).chi w ≠ 0 :=
      inv_ne_zero (by rw [← hθ_eval]; exact evalSL2_denom_ne_zero_on_extDomainScaled hsep θ hw.1)
    have hchi_z : (genSL2 D A hcard k).chi z ≠ 0 :=
      inv_ne_zero (by rw [← hθ_eval]; exact evalSL2_denom_ne_zero_on_extDomainScaled hsep θ hz.1)
    have hinf_w : omega_inf_sk D A hcard w ≠ 0 := omega_inf_sk_ne_zero hsep hw.1
    have hinf_z : omega_inf_sk D A hcard z ≠ 0 := omega_inf_sk_ne_zero hsep hz.1
    have hbw : burnsideExpP D A hcard k w ≠ 0 :=
      burnsideExpP_ne_zero hsep k (extDomainScaled_78_subset_34 D A hcard hw.1)
    have hbz : burnsideExpP D A hcard k z ≠ 0 :=
      burnsideExpP_ne_zero hsep k (extDomainScaled_78_subset_34 D A hcard hz.1)
    have hθz_orb : ∀ γ : SWord (A.card - 1),
        (genSL2 D A hcard k).act z ≠ (evalSL2 D A hcard γ).act w := by
      intro γ heq
      apply hz_orb (θ⁻¹ * γ)
      have hden_z : (genSL2 D A hcard k).denom z ≠ 0 := by
        rw [← hθ_eval]; exact evalSL2_denom_ne_zero_on_extDomainScaled hsep θ hz.1
      have hden_γw : (evalSL2 D A hcard γ).denom w ≠ 0 :=
        evalSL2_denom_ne_zero_on_extDomainScaled hsep γ hw.1
      rw [evalSL2_mul, evalSL2_inv, hθ_eval, MobiusSL2.act_mul _ _ hden_γw, ← heq,
        MobiusSL2.act_inv _ hden_z]
    have hwz_ne : omega_sk D A hcard w z ≠ 0 := by
      rw [omega_sk_skew]
      exact neg_ne_zero.mpr (omega_sk_ne_zero hsep hz.1 hw.1 (by simpa using hz_orb 1) (fun γ _ => hz_orb γ))
    have hθzw_ne : omega_sk D A hcard ((genSL2 D A hcard k).act z) w ≠ 0 :=
      omega_sk_ne_zero hsep hz.2 hw.1 (by simpa using hθz_orb 1) (fun γ _ => hθz_orb γ)
    have hmul1 := shiftQuotient_mul_symm hsep k hw.1 hw.2 hz.1 hz.2 hwz_ne hθzw_ne
    have hq1 : shiftQuotient D A hcard k w ((genSL2 D A hcard k).act z) =
        (s_fun w * burnsideExpP D A hcard k w) / ((μ_k : ℂ) * burnsideExpP D A hcard k z) := by
      have hrel := omega_sk_shift_eq_omega_inf_ratio hsep k hw.1 hw.2 hz.2
      rw [hμ z hz.1 hz.2] at hrel
      have hwθz_ne : omega_sk D A hcard w ((genSL2 D A hcard k).act z) ≠ 0 := by
        rw [omega_sk_skew]; exact neg_ne_zero.mpr hθzw_ne
      have hμc : (μ_k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hμ_pos.ne'
      simp only [shiftQuotient, s_fun]
      field_simp [hchi_w, hwθz_ne, hbw, hinf_w, hμc, hbz]
      linear_combination hrel
    have hq2 : shiftQuotient D A hcard k z w =
        (s_fun z * burnsideExpP D A hcard k z) / burnsideExpP D A hcard k w := by
      have hrel := omega_sk_shift_eq_omega_inf_ratio hsep k hz.1 hz.2 hw.1
      have hzw_ne : omega_sk D A hcard z w ≠ 0 := by
        rw [omega_sk_skew]; exact neg_ne_zero.mpr hwz_ne
      simp only [shiftQuotient, s_fun]
      field_simp [hchi_z, hzw_ne, hbz, hinf_z, hbw]
      linear_combination hrel
    rw [hq1, hq2] at hmul1
    have hμc : (μ_k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hμ_pos.ne'
    have hsimp : (s_fun w * burnsideExpP D A hcard k w) / ((μ_k : ℂ) * burnsideExpP D A hcard k z) *
        ((s_fun z * burnsideExpP D A hcard k z) / burnsideExpP D A hcard k w) =
        (s_fun w * s_fun z) / (μ_k : ℂ) := by
      field_simp [hμc, hbz, hbw]
    rw [hsimp, div_eq_one_iff_eq hμc] at hmul1
    exact hmul1
  -- Pick basepoint `w₀ = radialPoint D (activeIdx k) 0 0 ∈ U`
  let w₀ : ℂ := radialPoint D (activeIdx A hcard k) 0 0
  have hw₀ : w₀ ∈ U := by
    refine ⟨radialPoint_mem_extDomainScaled D A hcard (activeIdx_mem A hcard k) 0 (by norm_num), ?_⟩
    rw [act_genSL2_radialPoint]
    intro hmem
    simp only [mem_iUnion] at hmem
    rcases hmem with ⟨s, hs⟩
    have hw₀_ne_ref : w₀ ≠ D.center (refIdx A hcard) := fun h0 => by
      have hsep_kn := D.disjoint (activeIdx A hcard k) (refIdx A hcard) (activeIdx_ne_refIdx A hcard k)
      have hnorm : ‖w₀ - D.center (activeIdx A hcard k)‖ = D.radius (activeIdx A hcard k) := by
        simp [w₀, radialPoint, Real.norm_of_nonneg (D.radius_pos _).le]
      rw [h0, norm_sub_rev] at hnorm
      rw [dist_eq_norm] at hsep_kn
      linarith [D.radius_pos (refIdx A hcard)]
    have hinv_mem : circleInv (D.center (refIdx A hcard)) (D.radius (refIdx A hcard)) w₀ ∈
        schottkyDisk D A hcard (k, true) := by
      simp only [schottkyDisk, schottkyCenter, schottkyRadius, ↓reduceIte]
      rw [← mem_closedBall_iff_circleInv_mem_refImage]
      simp [w₀, radialPoint, mem_closedBall, dist_eq_norm, Real.norm_of_nonneg (D.radius_pos _).le]
    by_cases hs_eq : s = (k, true)
    · subst hs_eq
      simp only [schottkyCenter, schottkyRadius, ↓reduceIte, mem_closedBall, dist_eq_norm] at hs
      have hne := hw₀_ne_ref
      have hEq := norm_circleInv_sub_refImageCenter_sq D A hcard k hne
      have hnorm : ‖w₀ - D.center (activeIdx A hcard k)‖ = D.radius (activeIdx A hcard k) := by
        simp [w₀, radialPoint, Real.norm_of_nonneg (D.radius_pos _).le]
      rw [hnorm, sub_self, mul_zero, sub_eq_zero] at hEq
      nlinarith [refImageRadius_pos D A hcard k,
        norm_nonneg (circleInv (D.center (refIdx A hcard)) (D.radius (refIdx A hcard)) w₀ -
          refImageCenter D A hcard k)]
    · exact Set.disjoint_left.mp (schottkyDisk_disjoint D A hcard hs_eq)
        (closedBall_subset_closedBall (by nlinarith [schottkyRadius_pos D A hcard s]) hs) hinv_mem
  have hs_const : ∀ w ∈ U, s_fun w = s_fun w₀ := by
    intro w hw
    obtain ⟨z, hz, hz1, hz2⟩ := exists_point_avoiding_two_orbits hsep hU_open hU_sub hw₀ hw.1 hw₀.1
    have h1 := hprod_eq w hw z hz hz1
    have h2 := hprod_eq w₀ hw₀ z hz hz2
    have hsz_ne : s_fun z ≠ 0 := by
      intro h0; rw [h0, mul_zero] at h2
      exact Complex.ofReal_ne_zero.mpr hμ_pos.ne' h2.symm
    exact mul_right_cancel₀ hsz_ne (h1.trans h2.symm)
  have hs_sq : s_fun w₀ ^ 2 = (μ_k : ℂ) := by
    obtain ⟨z, hz, hz1, _⟩ := exists_point_avoiding_two_orbits hsep hU_open hU_sub hw₀ hw₀.1 hw₀.1
    have h1 := hprod_eq w₀ hw₀ z hz hz1
    rw [hs_const z hz, ← sq] at h1
    exact h1
  refine ⟨s_fun w₀, hs_sq, ?_, ?_⟩
  · intro ζ hζ hθζ
    have hEq := hs_const ζ ⟨hζ, hθζ⟩
    set θ := SWord.ofGen (k, true)
    have hθ_eval : evalSL2 D A hcard θ = genSL2 D A hcard k := by simp [θ, evalGen]
    have hchi_ζ : (genSL2 D A hcard k).chi ζ ≠ 0 :=
      inv_ne_zero (by rw [← hθ_eval]; exact evalSL2_denom_ne_zero_on_extDomainScaled hsep θ hζ)
    have hinf_ζ : omega_inf_sk D A hcard ζ ≠ 0 := omega_inf_sk_ne_zero hsep hζ
    have hbζ : burnsideExpP D A hcard k ζ ≠ 0 :=
      burnsideExpP_ne_zero hsep k (extDomainScaled_78_subset_34 D A hcard hζ)
    have hden_ne : (genSL2 D A hcard k).chi ζ * burnsideExpP D A hcard k ζ * omega_inf_sk D A hcard ζ ≠ 0 :=
      mul_ne_zero (mul_ne_zero hchi_ζ hbζ) hinf_ζ
    have hdiv := (div_eq_iff hden_ne).mp hEq
    linear_combination hdiv
  · intro ζ w hζ hθζ hw
    have hrel := omega_sk_shift_eq_omega_inf_ratio hsep k hζ hθζ hw
    have hinf_eq : omega_inf_sk D A hcard ((genSL2 D A hcard k).act ζ) =
        (genSL2 D A hcard k).chi ζ * s_fun w₀ * burnsideExpP D A hcard k ζ * omega_inf_sk D A hcard ζ := by
      have hEq := hs_const ζ ⟨hζ, hθζ⟩
      set θ := SWord.ofGen (k, true)
      have hθ_eval : evalSL2 D A hcard θ = genSL2 D A hcard k := by simp [θ, evalGen]
      have hchi_ζ : (genSL2 D A hcard k).chi ζ ≠ 0 :=
        inv_ne_zero (by rw [← hθ_eval]; exact evalSL2_denom_ne_zero_on_extDomainScaled hsep θ hζ)
      have hinf_ζ : omega_inf_sk D A hcard ζ ≠ 0 := omega_inf_sk_ne_zero hsep hζ
      have hbζ : burnsideExpP D A hcard k ζ ≠ 0 :=
        burnsideExpP_ne_zero hsep k (extDomainScaled_78_subset_34 D A hcard hζ)
      have hden_ne : (genSL2 D A hcard k).chi ζ * burnsideExpP D A hcard k ζ * omega_inf_sk D A hcard ζ ≠ 0 :=
        mul_ne_zero (mul_ne_zero hchi_ζ hbζ) hinf_ζ
      have hdiv := (div_eq_iff hden_ne).mp hEq
      linear_combination hdiv
    rw [hinf_eq] at hrel
    have hinf_ζ : omega_inf_sk D A hcard ζ ≠ 0 := omega_inf_sk_ne_zero hsep hζ
    have hbw : burnsideExpP D A hcard k w ≠ 0 :=
      burnsideExpP_ne_zero hsep k (extDomainScaled_78_subset_34 D A hcard hw)
    have hcancel : omega_sk D A hcard ((genSL2 D A hcard k).act ζ) w * burnsideExpP D A hcard k w =
        (genSL2 D A hcard k).chi ζ * s_fun w₀ * burnsideExpP D A hcard k ζ * omega_sk D A hcard ζ w := by
      apply mul_right_cancel₀ hinf_ζ
      linear_combination hrel
    field_simp [hbw]
    linear_combination hcancel


/-! ### Section 4D: Uniform Boundary Estimates and Negative-Trace Sign Pinning (`s = +√μ_k`) -/

/-- Under `IsSchottkySeparated D A hcard ρ`, distinct Schottky disks satisfy
`schottkyRadius s₁ ≤ Real.sqrt ρ * ‖z - u‖` for all `u ∈ schottkyDisk s₁` and `z ∈ schottkyDisk s₀`. -/
lemma schottkyRadius_le_sqrt_rho_mul_dist {n : ℕ} {D : DiskFamily n} {A : Finset (Fin n)}
    {hcard : 2 ≤ A.card} {ρ : ℝ} (hsep : IsSchottkySeparated D A hcard ρ)
    {s₁ s₀ : SignedGen (A.card - 1)} (hne : s₁ ≠ s₀)
    {u z : ℂ} (hu : u ∈ schottkyDisk D A hcard s₁) (hz : z ∈ schottkyDisk D A hcard s₀) :
    schottkyRadius D A hcard s₁ ≤ Real.sqrt ρ * ‖z - u‖ := by
  set z_n := D.center (refIdx A hcard)
  set r_n := D.radius (refIdx A hcard)
  have hrn_pos : 0 < r_n := D.radius_pos _
  have hsq_pos : 0 < Real.sqrt ρ := Real.sqrt_pos.mpr hsep.rho_pos
  rcases s₁ with ⟨i, b₁⟩
  rcases s₀ with ⟨j, b₀⟩
  cases b₁ <;> cases b₀
  · -- Both active disks: i ≠ j
    have hij : i ≠ j := fun h => hne (by rw [h])
    simp only [schottkyDisk, schottkyCenter, schottkyRadius, Bool.false_eq_true, ↓reduceIte,
      mem_closedBall, dist_eq_norm] at hu hz ⊢
    set d_ij := ‖D.center (activeIdx A hcard i) - D.center (activeIdx A hcard j)‖
    have hri_8 : D.radius (activeIdx A hcard i) ≤ (1 / 8) * d_ij := by
      simpa [dist_eq_norm] using hsep.radius_le_eighth_dist (activeIdx_mem A hcard i)
        (activeIdx_mem A hcard i) (activeIdx_mem A hcard j) (activeIdx_ne_of_ne A hcard hij)
    have hrj_8 : D.radius (activeIdx A hcard j) ≤ (1 / 8) * d_ij := by
      simpa [dist_eq_norm] using hsep.radius_le_eighth_dist (activeIdx_mem A hcard j)
        (activeIdx_mem A hcard i) (activeIdx_mem A hcard j) (activeIdx_ne_of_ne A hcard hij)
    have hri_ρ : D.radius (activeIdx A hcard i) ≤ (Real.sqrt ρ / 4) * d_ij := by
      simpa [dist_eq_norm] using hsep.radius_le_sqrt_rho_div_four_dist (activeIdx_mem A hcard i)
        (activeIdx_mem A hcard i) (activeIdx_mem A hcard j) (activeIdx_ne_of_ne A hcard hij)
    have htri1 := dist_triangle (D.center (activeIdx A hcard i)) u (D.center (activeIdx A hcard j))
    have htri2 := dist_triangle u z (D.center (activeIdx A hcard j))
    rw [dist_comm (D.center (activeIdx A hcard i)) u] at htri1
    rw [dist_comm u z] at htri2
    simp only [dist_eq_norm] at htri1 htri2
    have hdist_ge : (3 / 4) * d_ij ≤ ‖z - u‖ := by linarith
    have hmul := mul_le_mul_of_nonneg_left hdist_ge hsq_pos.le
    have hdij_nn : 0 ≤ d_ij := norm_nonneg _
    nlinarith
  · -- s₁ = (i, false), s₀ = (j, true) (inside ball z_n r_n)
    simp only [schottkyDisk, schottkyCenter, schottkyRadius, Bool.false_eq_true, ↓reduceIte,
      mem_closedBall, dist_eq_norm] at hu ⊢
    have hz_ref := refImage_subset_ball_ref D A hcard j hz
    rw [mem_ball, dist_eq_norm] at hz_ref
    set d_i := ‖D.center (activeIdx A hcard i) - z_n‖
    have hri_8 : D.radius (activeIdx A hcard i) ≤ (1 / 8) * d_i := by
      simpa [dist_eq_norm] using hsep.radius_le_eighth_dist (activeIdx_mem A hcard i)
        (activeIdx_mem A hcard i) (refIdx_mem A hcard) (activeIdx_ne_refIdx A hcard i)
    have hrn_8 : r_n ≤ (1 / 8) * d_i := by
      simpa [dist_eq_norm] using hsep.radius_le_eighth_dist (refIdx_mem A hcard)
        (activeIdx_mem A hcard i) (refIdx_mem A hcard) (activeIdx_ne_refIdx A hcard i)
    have hri_ρ : D.radius (activeIdx A hcard i) ≤ (Real.sqrt ρ / 4) * d_i := by
      simpa [dist_eq_norm] using hsep.radius_le_sqrt_rho_div_four_dist (activeIdx_mem A hcard i)
        (activeIdx_mem A hcard i) (refIdx_mem A hcard) (activeIdx_ne_refIdx A hcard i)
    have htri1 := dist_triangle (D.center (activeIdx A hcard i)) u z_n
    have htri2 := dist_triangle u z z_n
    rw [dist_comm (D.center (activeIdx A hcard i)) u] at htri1
    rw [dist_comm u z] at htri2
    simp only [dist_eq_norm] at htri1 htri2
    have hdist_ge : (3 / 4) * d_i ≤ ‖z - u‖ := by linarith
    nlinarith
  · -- s₁ = (i, true) (inside ball z_n r_n), s₀ = (j, false)
    simp only [schottkyDisk, schottkyCenter, schottkyRadius, Bool.false_eq_true, ↓reduceIte,
      mem_closedBall, dist_eq_norm] at hz ⊢
    have hu_ref := refImage_subset_ball_ref D A hcard i hu
    rw [mem_ball, dist_eq_norm] at hu_ref
    set d_j := ‖D.center (activeIdx A hcard j) - z_n‖
    have hrj_8 : D.radius (activeIdx A hcard j) ≤ (1 / 8) * d_j := by
      simpa [dist_eq_norm] using hsep.radius_le_eighth_dist (activeIdx_mem A hcard j)
        (activeIdx_mem A hcard j) (refIdx_mem A hcard) (activeIdx_ne_refIdx A hcard j)
    have hrn_8 : r_n ≤ (1 / 8) * d_j := by
      simpa [dist_eq_norm] using hsep.radius_le_eighth_dist (refIdx_mem A hcard)
        (activeIdx_mem A hcard j) (refIdx_mem A hcard) (activeIdx_ne_refIdx A hcard j)
    have hrn_ρ : r_n ≤ (Real.sqrt ρ / 4) * d_j := by
      simpa [dist_eq_norm] using hsep.radius_le_sqrt_rho_div_four_dist (refIdx_mem A hcard)
        (activeIdx_mem A hcard j) (refIdx_mem A hcard) (activeIdx_ne_refIdx A hcard j)
    have hrad_le_rn : refImageRadius D A hcard i ≤ r_n := by
      set d_i := ‖D.center (activeIdx A hcard i) - z_n‖
      set r_i := D.radius (activeIdx A hcard i)
      have hα_pos := center_dist_sq_sub_radius_sq_pos D A hcard i
      have hri_8 : r_i ≤ (1 / 8) * d_i := by
        simpa [dist_eq_norm] using hsep.radius_le_eighth_dist (activeIdx_mem A hcard i)
          (activeIdx_mem A hcard i) (refIdx_mem A hcard) (activeIdx_ne_refIdx A hcard i)
      have hrn_8i : r_n ≤ (1 / 8) * d_i := by
        simpa [dist_eq_norm] using hsep.radius_le_eighth_dist (refIdx_mem A hcard)
          (activeIdx_mem A hcard i) (refIdx_mem A hcard) (activeIdx_ne_refIdx A hcard i)
      change r_n ^ 2 * r_i / (d_i ^ 2 - r_i ^ 2) ≤ r_n
      rw [div_le_iff₀ hα_pos]
      have hα_ge : (63 / 64) * d_i ^ 2 ≤ d_i ^ 2 - r_i ^ 2 := by nlinarith [D.radius_pos (activeIdx A hcard i)]
      have h1 : (63 / 64) * r_n * d_i ^ 2 ≤ r_n * (d_i ^ 2 - r_i ^ 2) := by
        nlinarith [mul_le_mul_of_nonneg_left hα_ge hrn_pos.le]
      have h2 : r_n * r_i ≤ (1 / 64) * d_i ^ 2 := by nlinarith [D.radius_pos (activeIdx A hcard i)]
      have h3 : r_n ^ 2 * r_i ≤ (1 / 64) * r_n * d_i ^ 2 := by
        nlinarith [mul_le_mul_of_nonneg_left h2 hrn_pos.le]
      have h4 : 0 < r_n * d_i ^ 2 := mul_pos hrn_pos (sq_pos_of_pos (center_dist_pos D A hcard i))
      linarith
    have htri1 := dist_triangle (D.center (activeIdx A hcard j)) z z_n
    have htri2 := dist_triangle z u z_n
    rw [dist_comm (D.center (activeIdx A hcard j)) z] at htri1
    simp only [dist_eq_norm] at htri1 htri2
    have hdist_ge : (3 / 4) * d_j ≤ ‖z - u‖ := by linarith
    nlinarith
  · -- Both reflected disks: i ≠ j, invert back via σ_n
    have hij : i ≠ j := fun h => hne (by rw [h])
    simp only [schottkyRadius, ↓reduceIte]
    have hu_ne : u ≠ z_n := fun h0 => by
      change u ∈ closedBall (refImageCenter D A hcard i) (refImageRadius D A hcard i) at hu
      rw [h0] at hu; exact refCenter_notMem_refImage D A hcard i hu
    have hz_ne : z ≠ z_n := fun h0 => by
      change z ∈ closedBall (refImageCenter D A hcard j) (refImageRadius D A hcard j) at hz
      rw [h0] at hz; exact refCenter_notMem_refImage D A hcard j hz
    let u' := circleInv z_n r_n u
    let z' := circleInv z_n r_n z
    have hu'_mem : u' ∈ closedBall (D.center (activeIdx A hcard i)) (D.radius (activeIdx A hcard i)) := by
      have h := (mem_schottkyDisk_iff_circleInv_mem_inv D A hcard (i, true) u).mp hu
      simpa [schottkyDisk, schottkyCenter, schottkyRadius, SignedGen.inv] using h
    have hz'_mem : z' ∈ closedBall (D.center (activeIdx A hcard j)) (D.radius (activeIdx A hcard j)) := by
      have h := (mem_schottkyDisk_iff_circleInv_mem_inv D A hcard (j, true) z).mp hz
      simpa [schottkyDisk, schottkyCenter, schottkyRadius, SignedGen.inv] using h
    have hu'_ne : u' ≠ z_n := circleInv_ne_center hrn_pos.ne' hu_ne
    have hz'_ne : z' ≠ z_n := circleInv_ne_center hrn_pos.ne' hz_ne
    have hinv_diff : ‖z - u‖ = r_n ^ 2 * ‖z' - u'‖ / (‖z' - z_n‖ * ‖u' - z_n‖) := by
      have hsub := circleInv_sub_circleInv (z₀ := z_n) (r := r_n) hz'_ne hu'_ne
      rw [circleInv_involutive hrn_pos.ne' hz_ne, circleInv_involutive hrn_pos.ne' hu_ne] at hsub
      rw [hsub, norm_div, norm_mul, norm_mul, norm_neg, Complex.norm_real,
        Real.norm_of_nonneg (sq_nonneg r_n), Complex.norm_conj, Complex.norm_conj, Complex.norm_conj,
        norm_sub_rev]
    set z_i := D.center (activeIdx A hcard i)
    set r_i := D.radius (activeIdx A hcard i)
    set z_j := D.center (activeIdx A hcard j)
    set r_j := D.radius (activeIdx A hcard j)
    set d_i := ‖z_i - z_n‖
    set d_j := ‖z_j - z_n‖
    set d_ij := ‖z_i - z_j‖
    have hdi_pos : 0 < d_i := center_dist_pos D A hcard i
    have hdj_pos : 0 < d_j := center_dist_pos D A hcard j
    have hdij_pos : 0 < d_ij := by
      have hsep_ij := D.disjoint (activeIdx A hcard i) (activeIdx A hcard j) (activeIdx_ne_of_ne A hcard hij)
      rw [dist_eq_norm] at hsep_ij
      linarith [D.radius_pos (activeIdx A hcard i), D.radius_pos (activeIdx A hcard j)]
    have hri_8i : r_i ≤ (1 / 8) * d_i := by
      simpa [dist_eq_norm] using hsep.radius_le_eighth_dist (activeIdx_mem A hcard i)
        (activeIdx_mem A hcard i) (refIdx_mem A hcard) (activeIdx_ne_refIdx A hcard i)
    have hrj_8j : r_j ≤ (1 / 8) * d_j := by
      simpa [dist_eq_norm] using hsep.radius_le_eighth_dist (activeIdx_mem A hcard j)
        (activeIdx_mem A hcard j) (refIdx_mem A hcard) (activeIdx_ne_refIdx A hcard j)
    have hri_8ij : r_i ≤ (1 / 8) * d_ij := by
      simpa [dist_eq_norm] using hsep.radius_le_eighth_dist (activeIdx_mem A hcard i)
        (activeIdx_mem A hcard i) (activeIdx_mem A hcard j) (activeIdx_ne_of_ne A hcard hij)
    have hrj_8ij : r_j ≤ (1 / 8) * d_ij := by
      simpa [dist_eq_norm] using hsep.radius_le_eighth_dist (activeIdx_mem A hcard j)
        (activeIdx_mem A hcard i) (activeIdx_mem A hcard j) (activeIdx_ne_of_ne A hcard hij)
    have hri_ρi : r_i ≤ (Real.sqrt ρ / 4) * d_i := by
      simpa [dist_eq_norm] using hsep.radius_le_sqrt_rho_div_four_dist (activeIdx_mem A hcard i)
        (activeIdx_mem A hcard i) (refIdx_mem A hcard) (activeIdx_ne_refIdx A hcard i)
    have hri_ρij : r_i ≤ (Real.sqrt ρ / 4) * d_ij := by
      simpa [dist_eq_norm] using hsep.radius_le_sqrt_rho_div_four_dist (activeIdx_mem A hcard i)
        (activeIdx_mem A hcard i) (activeIdx_mem A hcard j) (activeIdx_ne_of_ne A hcard hij)
    rw [mem_closedBall, dist_eq_norm] at hu'_mem hz'_mem
    have hdiff_ge : (3 / 4) * d_ij ≤ ‖z' - u'‖ := by
      have h1 := dist_triangle z_i u' z_j
      have h2 := dist_triangle u' z' z_j
      rw [dist_comm z_i u'] at h1
      rw [dist_comm u' z'] at h2
      simp only [dist_eq_norm] at h1 h2
      linarith
    have hu'n_le : ‖u' - z_n‖ ≤ (9 / 8) * d_i := by
      have h := dist_triangle u' z_i z_n; simp only [dist_eq_norm] at h; linarith
    have hz'n_le : ‖z' - z_n‖ ≤ (9 / 8) * d_j := by
      have h := dist_triangle z' z_j z_n; simp only [dist_eq_norm] at h; linarith
    have hu'n_pos : 0 < ‖u' - z_n‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hu'_ne)
    have hz'n_pos : 0 < ‖z' - z_n‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hz'_ne)
    have hdist_ge : (16 / 27) * (r_n ^ 2 * d_ij / (d_j * d_i)) ≤ ‖z - u‖ := by
      rw [hinv_diff]
      have hnum : r_n ^ 2 * ((3 / 4) * d_ij) ≤ r_n ^ 2 * ‖z' - u'‖ :=
        mul_le_mul_of_nonneg_left hdiff_ge (sq_nonneg r_n)
      have hden : ‖z' - z_n‖ * ‖u' - z_n‖ ≤ ((9 / 8) * d_j) * ((9 / 8) * d_i) :=
        mul_le_mul hz'n_le hu'n_le hu'n_pos.le (by positivity)
      have hstep := div_le_div₀ (by positivity) hnum (mul_pos hz'n_pos hu'n_pos) hden
      have hsimp : r_n ^ 2 * ((3 / 4) * d_ij) / (((9 / 8) * d_j) * ((9 / 8) * d_i)) =
          (16 / 27) * (r_n ^ 2 * d_ij / (d_j * d_i)) := by field_simp [hdj_pos.ne', hdi_pos.ne']; ring
      linarith
    have hα_pos := center_dist_sq_sub_radius_sq_pos D A hcard i
    have hα_ge : (63 / 64) * d_i ^ 2 ≤ d_i ^ 2 - r_i ^ 2 := by nlinarith [D.radius_pos (activeIdx A hcard i)]
    have hrad_le : refImageRadius D A hcard i ≤ (64 / 63) * (r_n ^ 2 * r_i / d_i ^ 2) := by
      change r_n ^ 2 * r_i / (d_i ^ 2 - r_i ^ 2) ≤ _
      have hri_pos : 0 < r_i := D.radius_pos _
      have h1 : r_n ^ 2 * r_i / (d_i ^ 2 - r_i ^ 2) ≤ r_n ^ 2 * r_i / ((63 / 64) * d_i ^ 2) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hα_ge
      have h2 : r_n ^ 2 * r_i / ((63 / 64) * d_i ^ 2) = (64 / 63) * (r_n ^ 2 * r_i / d_i ^ 2) := by
        field_simp [hdi_pos.ne']
      linarith
    have hdj_tri : d_j ≤ d_ij + d_i := by
      have h := dist_triangle z_j z_i z_n
      rw [dist_comm z_j z_i] at h
      simp only [dist_eq_norm] at h
      exact h
    have hri_dj : r_i * d_j ≤ (Real.sqrt ρ / 2) * (d_i * d_ij) := by
      have h1 : r_i * d_j ≤ r_i * d_ij + r_i * d_i := by
        have := mul_le_mul_of_nonneg_left hdj_tri (D.radius_pos (activeIdx A hcard i)).le
        linarith
      have h2 : r_i * d_ij ≤ (Real.sqrt ρ / 4) * d_i * d_ij :=
        mul_le_mul_of_nonneg_right hri_ρi hdij_pos.le
      have h3 : r_i * d_i ≤ (Real.sqrt ρ / 4) * d_ij * d_i :=
        mul_le_mul_of_nonneg_right hri_ρij hdi_pos.le
      linarith
    have hratio : r_n ^ 2 * r_i / d_i ^ 2 ≤ (Real.sqrt ρ / 2) * (r_n ^ 2 * d_ij / (d_j * d_i)) := by
      have hmul : r_n ^ 2 * (r_i * d_j) ≤ r_n ^ 2 * ((Real.sqrt ρ / 2) * (d_i * d_ij)) :=
        mul_le_mul_of_nonneg_left hri_dj (sq_nonneg r_n)
      rw [div_le_iff₀ (sq_pos_of_pos hdi_pos)]
      have hrew : (Real.sqrt ρ / 2) * (r_n ^ 2 * d_ij / (d_j * d_i)) * d_i ^ 2 =
          r_n ^ 2 * ((Real.sqrt ρ / 2) * (d_i * d_ij)) / d_j := by
        field_simp [hdi_pos.ne', hdj_pos.ne']
      rw [hrew, le_div_iff₀ hdj_pos]
      linarith
    have hcomb : refImageRadius D A hcard i ≤ (6 / 7) * Real.sqrt ρ * ‖z - u‖ := by
      have h1 : refImageRadius D A hcard i ≤ (64 / 63) * ((Real.sqrt ρ / 2) * (r_n ^ 2 * d_ij / (d_j * d_i))) :=
        hrad_le.trans (mul_le_mul_of_nonneg_left hratio (by norm_num))
      have h2 : (64 / 63) * ((Real.sqrt ρ / 2) * (r_n ^ 2 * d_ij / (d_j * d_i))) =
          (6 / 7) * Real.sqrt ρ * ((16 / 27) * (r_n ^ 2 * d_ij / (d_j * d_i))) := by ring
      have h3 := mul_le_mul_of_nonneg_left hdist_ge (show 0 ≤ (6 / 7) * Real.sqrt ρ by positivity)
      linarith
    have hnn : 0 ≤ Real.sqrt ρ * ‖z - u‖ := mul_nonneg hsq_pos.le (norm_nonneg _)
    linarith

/-- A point on the boundary circle `∂D_{s₀}` lies in `extDomainScaled (7/8)` and is mapped by
`evalGen s₀.inv` into `schottkyDisk s₀.inv`. -/
lemma mem_extDomainScaled_and_evalGen_of_bdry {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n))
    (hcard : 2 ≤ A.card) (s₀ : SignedGen (A.card - 1)) {z : ℂ}
    (hz : ‖z - schottkyCenter D A hcard s₀‖ = schottkyRadius D A hcard s₀) :
    z ∈ extDomainScaled D A hcard (7 / 8) ∧
    (evalGen D A hcard s₀.inv).denom z ≠ 0 ∧
    (evalGen D A hcard s₀.inv).act z ∈ schottkyDisk D A hcard s₀.inv := by
  have hz_mem : z ∈ schottkyDisk D A hcard s₀ := by
    simp only [schottkyDisk, mem_closedBall, dist_eq_norm, hz, le_refl]
  have hz_ext : z ∈ extDomainScaled D A hcard (7 / 8) := by
    intro hmem
    simp only [mem_iUnion] at hmem
    rcases hmem with ⟨s, hs⟩
    by_cases hss : s = s₀
    · subst hss
      rw [mem_closedBall, dist_eq_norm, hz] at hs
      linarith [schottkyRadius_pos D A hcard s]
    · exact Set.disjoint_left.mp (schottkyDisk_disjoint D A hcard hss)
        (closedBall_subset_closedBall (by nlinarith [schottkyRadius_pos D A hcard s]) hs) hz_mem
  have hgen_act : (evalGen D A hcard s₀.inv).denom z ≠ 0 ∧
      (evalGen D A hcard s₀.inv).act z ∈ schottkyDisk D A hcard s₀.inv := by
    rcases s₀ with ⟨k, b⟩
    set z_k := D.center (activeIdx A hcard k)
    set r_k := D.radius (activeIdx A hcard k)
    set z_n := D.center (refIdx A hcard)
    set r_n := D.radius (refIdx A hcard)
    have hrk_pos : 0 < r_k := D.radius_pos _
    have hrn_pos : 0 < r_n := D.radius_pos _
    cases b
    · simp only [schottkyCenter, schottkyRadius, Bool.false_eq_true, ↓reduceIte] at hz
      have hzk_ne : z ≠ z_k := fun h0 => by rw [h0, sub_self, norm_zero] at hz; linarith
      have hden : (genSL2 D A hcard k).denom z ≠ 0 := by
        intro h0
        have hchi0 : ‖(genSL2 D A hcard k).chi z‖ = 0 := by
          change ‖((genSL2 D A hcard k).denom z)⁻¹‖ = 0; rw [h0, inv_zero, norm_zero]
        rw [norm_chi_genSL2] at hchi0
        have hpole_lt : ‖circleInv z_k r_k z_n - z_k‖ < r_k := by
          have hsep := D.disjoint (activeIdx A hcard k) (refIdx A hcard) (activeIdx_ne_refIdx A hcard k)
          rw [dist_comm, dist_eq_norm] at hsep
          exact circleInv_maps_ext_to_int hrk_pos (by linarith)
        have hz_ne_pole : z ≠ circleInv z_k r_k z_n := fun h => by rw [h] at hz; linarith
        have hpos : 0 < r_n * r_k / (‖z_k - z_n‖ * ‖z - circleInv z_k r_k z_n‖) :=
          div_pos (mul_pos hrn_pos hrk_pos)
            (mul_pos (center_dist_pos D A hcard k) (norm_pos_iff.mpr (sub_ne_zero.mpr hz_ne_pole)))
        linarith
      refine ⟨by simpa [evalGen, SignedGen.inv] using hden, ?_⟩
      simp only [evalGen, SignedGen.inv, Bool.not_false, ↓reduceIte, schottkyDisk, schottkyCenter,
        schottkyRadius]
      rw [act_genSL2 D A hcard k hzk_ne hden, circleInv_fix_boundary hrk_pos hz,
        ← mem_closedBall_iff_circleInv_mem_refImage]
      simp [mem_closedBall, dist_eq_norm, hz]
    · simp only [schottkyCenter, schottkyRadius, ↓reduceIte] at hz
      have hzn_ne : z ≠ z_n := fun h0 => by
        change z ∈ closedBall (refImageCenter D A hcard k) (refImageRadius D A hcard k) at hz_mem
        rw [h0] at hz_mem; exact refCenter_notMem_refImage D A hcard k hz_mem
      have hden : (genSL2 D A hcard k)⁻¹.denom z ≠ 0 := by
        intro h0
        have hchi0 : ‖(genSL2 D A hcard k)⁻¹.chi z‖ = 0 := by
          change ‖((genSL2 D A hcard k)⁻¹.denom z)⁻¹‖ = 0; rw [h0, inv_zero, norm_zero]
        rw [norm_chi_genSL2_inv] at hchi0
        have hpole_in : circleInv z_n r_n z_k ∈ ball (refImageCenter D A hcard k) (refImageRadius D A hcard k) := by
          rw [← mem_ball_iff_circleInv_mem_refImage]; exact mem_ball_self hrk_pos
        rw [mem_ball, dist_eq_norm] at hpole_in
        have hz_ne_pole : z ≠ circleInv z_n r_n z_k := fun h => by rw [h] at hz; linarith
        have hpos : 0 < r_n * r_k / (‖z_k - z_n‖ * ‖z - circleInv z_n r_n z_k‖) :=
          div_pos (mul_pos hrn_pos hrk_pos)
            (mul_pos (center_dist_pos D A hcard k) (norm_pos_iff.mpr (sub_ne_zero.mpr hz_ne_pole)))
        linarith
      refine ⟨by simpa [evalGen, SignedGen.inv] using hden, ?_⟩
      simp only [evalGen, SignedGen.inv, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        schottkyDisk, schottkyCenter, schottkyRadius]
      rw [act_genSL2_inv D A hcard k hzn_ne hden]
      have hzero : ‖circleInv z_n r_n z - z_k‖ ^ 2 - r_k ^ 2 = 0 := by
        have hfac2 : 0 < r_n ^ 4 / (‖circleInv z_n r_n z - z_n‖ ^ 2 * (‖z_k - z_n‖ ^ 2 - r_k ^ 2)) :=
          div_pos (pow_pos hrn_pos 4)
            (mul_pos (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (circleInv_ne_center hrn_pos.ne' hzn_ne))))
              (center_dist_sq_sub_radius_sq_pos D A hcard k))
        have h2 := norm_circleInv_sub_refImageCenter_sq D A hcard k
          (circleInv_ne_center hrn_pos.ne' hzn_ne)
        rw [circleInv_involutive hrn_pos.ne' hzn_ne, hz, sub_self] at h2
        exact (mul_eq_zero.mp h2.symm).resolve_left hfac2.ne'
      have hnorm_u : ‖circleInv z_n r_n z - z_k‖ = r_k := by
        nlinarith [norm_nonneg (circleInv z_n r_n z - z_k)]
      rw [circleInv_fix_boundary hrk_pos hnorm_u, mem_closedBall, dist_eq_norm]
      exact hnorm_u.le
  exact ⟨hz_ext, hgen_act.1, hgen_act.2⟩

/-- Contraction diameter bound on any disjoint Schottky disk `schottkyDisk s_prev`. -/
lemma norm_evalList_act_sub_act_of_mem_disk {n : ℕ} {D : DiskFamily n} {A : Finset (Fin n)}
    {hcard : 2 ≤ A.card} {ρ : ℝ} (hsep : IsSchottkySeparated D A hcard ρ)
    {l : List (SignedGen (A.card - 1))} {s₁ s_last s_prev : SignedGen (A.card - 1)}
    (hred : IsReduced l) (hhead : l.head? = some s₁) (hlast : l.getLast? = some s_last)
    (hne : s_prev ≠ s_last.inv) {u v : ℂ}
    (hu : u ∈ schottkyDisk D A hcard s_prev) (hv : v ∈ schottkyDisk D A hcard s_prev) :
    ‖(evalList D A hcard l).act u - (evalList D A hcard l).act v‖ ≤
      2 * schottkyRadius D A hcard s₁ * ρ ^ l.length := by
  have hu_not : u ∉ schottkyDisk D A hcard s_last.inv :=
    Set.disjoint_left.mp (schottkyDisk_disjoint D A hcard hne) hu
  have hv_not : v ∉ schottkyDisk D A hcard s_last.inv :=
    Set.disjoint_left.mp (schottkyDisk_disjoint D A hcard hne) hv
  have hden_u := (evalList_ping_pong D A hcard l s₁ s_last hred hhead hlast hu_not).1
  have hden_v := (evalList_ping_pong D A hcard l s₁ s_last hred hhead hlast hv_not).1
  have hwu := evalList_weighted_chi_sq_of_mem_disk hsep l s₁ s_last s_prev hred hhead hlast hne hu
  have hwv := evalList_weighted_chi_sq_of_mem_disk hsep l s₁ s_last s_prev hred hhead hlast hne hv
  have hrp_pos := schottkyRadius_pos D A hcard s_prev
  have hr1_pos := schottkyRadius_pos D A hcard s₁
  have hprod : ‖(evalList D A hcard l).chi u‖ * ‖(evalList D A hcard l).chi v‖ *
      (schottkyRadius D A hcard s_prev / schottkyRadius D A hcard s₁) ≤ ρ ^ l.length := by
    have hsq : (‖(evalList D A hcard l).chi u‖ * ‖(evalList D A hcard l).chi v‖ *
        (schottkyRadius D A hcard s_prev / schottkyRadius D A hcard s₁)) ^ 2 ≤ (ρ ^ l.length) ^ 2 := by
      have hmul := mul_le_mul hwu hwv (mul_nonneg (sq_nonneg _) (div_nonneg hrp_pos.le hr1_pos.le))
        (pow_nonneg hsep.rho_pos.le _)
      have hrew : (‖(evalList D A hcard l).chi u‖ * ‖(evalList D A hcard l).chi v‖ *
          (schottkyRadius D A hcard s_prev / schottkyRadius D A hcard s₁)) ^ 2 =
          (‖(evalList D A hcard l).chi u‖ ^ 2 * (schottkyRadius D A hcard s_prev / schottkyRadius D A hcard s₁)) *
          (‖(evalList D A hcard l).chi v‖ ^ 2 * (schottkyRadius D A hcard s_prev / schottkyRadius D A hcard s₁)) := by
        ring
      rw [hrew, sq (ρ ^ l.length)]
      exact hmul
    nlinarith [mul_nonneg (mul_nonneg (norm_nonneg ((evalList D A hcard l).chi u))
      (norm_nonneg ((evalList D A hcard l).chi v))) (div_nonneg hrp_pos.le hr1_pos.le),
      pow_nonneg hsep.rho_pos.le l.length]
  have huv : ‖u - v‖ ≤ 2 * schottkyRadius D A hcard s_prev := by
    rw [schottkyDisk, mem_closedBall, dist_eq_norm] at hu hv
    have htri := dist_triangle u (schottkyCenter D A hcard s_prev) v
    rw [dist_comm (schottkyCenter D A hcard s_prev) v] at htri
    simp only [dist_eq_norm] at htri
    linarith
  rw [MobiusSL2.act_sub_act _ hden_u hden_v, norm_mul, norm_mul]
  calc
    ‖u - v‖ * ‖(evalList D A hcard l).chi u‖ * ‖(evalList D A hcard l).chi v‖
        = ‖u - v‖ * (‖(evalList D A hcard l).chi u‖ * ‖(evalList D A hcard l).chi v‖) := by ring
    _ ≤ (2 * schottkyRadius D A hcard s_prev) *
          (‖(evalList D A hcard l).chi u‖ * ‖(evalList D A hcard l).chi v‖) :=
          mul_le_mul_of_nonneg_right huv (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    _ = 2 * schottkyRadius D A hcard s₁ *
          (‖(evalList D A hcard l).chi u‖ * ‖(evalList D A hcard l).chi v‖ *
            (schottkyRadius D A hcard s_prev / schottkyRadius D A hcard s₁)) := by
          field_simp [hr1_pos.ne']
    _ ≤ 2 * schottkyRadius D A hcard s₁ * ρ ^ l.length :=
          mul_le_mul_of_nonneg_left hprod (by positivity)


/-- Uniform boundary factor bound for `omegaInfFactor z γ - 1` on `∂D_{s₀}` with ZERO dependence
on `D` (only on `ρ`). -/
lemma norm_omegaInfFactor_sub_one_on_bdry {n : ℕ} {D : DiskFamily n} {A : Finset (Fin n)}
    {hcard : 2 ≤ A.card} {ρ : ℝ} (hsep : IsSchottkySeparated D A hcard ρ)
    (s₀ : SignedGen (A.card - 1)) {z : ℂ}
    (hz : ‖z - schottkyCenter D A hcard s₀‖ = schottkyRadius D A hcard s₀)
    {γ : SWord (A.card - 1)} (hγ : γ ≠ 1) :
    (γ.length = 1 → ‖omegaInfFactor D A hcard z γ - 1‖ ≤ 2 * Real.sqrt ρ) ∧
    (2 ≤ γ.length → ‖omegaInfFactor D A hcard z γ - 1‖ ≤ 8 * ρ ^ (γ.length - 1)) := by
  have hz_bdry := mem_extDomainScaled_and_evalGen_of_bdry D A hcard s₀ hz
  have hz_ext : z ∈ extDomainScaled D A hcard (7 / 8) := hz_bdry.1
  have hz_mem : z ∈ schottkyDisk D A hcard s₀ := by
    simp only [schottkyDisk, mem_closedBall, dist_eq_norm, hz, le_refl]
  have hsq_pos : 0 < Real.sqrt ρ := Real.sqrt_pos.mpr hsep.rho_pos
  have hlen1_self : ‖omegaInfFactor D A hcard z (SWord.ofGen s₀) - 1‖ ≤ 2 * Real.sqrt ρ := by
    have hzz : z ≠ (evalSL2 D A hcard (SWord.ofGen s₀)).act z :=
      sub_act_ne_zero_on_extDomainScaled hsep (by intro h; have := congrArg Subtype.val h; simp at this) hz_ext
    rw [omegaInfFactor_sub_one D A hcard hzz, norm_div]
    have heval : evalSL2 D A hcard (SWord.ofGen s₀) = evalGen D A hcard s₀ := evalSL2_ofGen _ _ _ _
    rw [heval]
    have hact34 := evalGen_maps_other_disk_to_scaled hsep (SignedGen.inv_ne_self s₀).symm hz_mem
    have hden_ge : (1 / 4) * schottkyRadius D A hcard s₀ ≤ ‖z - (evalGen D A hcard s₀).act z‖ := by
      rw [mem_closedBall, dist_eq_norm] at hact34
      have htri := dist_triangle z ((evalGen D A hcard s₀).act z) (schottkyCenter D A hcard s₀)
      simp only [dist_eq_norm] at htri
      linarith
    have hR0_pos := schottkyRadius_pos D A hcard s₀
    have hnum_le : ‖(evalGen D A hcard s₀).act z - actInf (evalGen D A hcard s₀)‖ ≤
        (1 / 2) * Real.sqrt ρ * schottkyRadius D A hcard s₀ := by
      rcases s₀ with ⟨k, b⟩
      set z_k := D.center (activeIdx A hcard k)
      set r_k := D.radius (activeIdx A hcard k)
      set z_n := D.center (refIdx A hcard)
      set r_n := D.radius (refIdx A hcard)
      set d_k := ‖z_k - z_n‖
      have hrk_pos : 0 < r_k := D.radius_pos _
      have hrn_pos : 0 < r_n := D.radius_pos _
      have hdk_pos : 0 < d_k := center_dist_pos D A hcard k
      have hrk_8 : r_k ≤ (1 / 8) * d_k := by
        simpa [dist_eq_norm] using hsep.radius_le_eighth_dist (activeIdx_mem A hcard k)
          (activeIdx_mem A hcard k) (refIdx_mem A hcard) (activeIdx_ne_refIdx A hcard k)
      have hrn_8 : r_n ≤ (1 / 8) * d_k := by
        simpa [dist_eq_norm] using hsep.radius_le_eighth_dist (refIdx_mem A hcard)
          (activeIdx_mem A hcard k) (refIdx_mem A hcard) (activeIdx_ne_refIdx A hcard k)
      have hrk_ρ : r_k ≤ (Real.sqrt ρ / 4) * d_k := by
        simpa [dist_eq_norm] using hsep.radius_le_sqrt_rho_div_four_dist (activeIdx_mem A hcard k)
          (activeIdx_mem A hcard k) (refIdx_mem A hcard) (activeIdx_ne_refIdx A hcard k)
      have hden_s : (evalGen D A hcard (k, b)).denom z ≠ 0 := by
        rw [← evalSL2_ofGen D A hcard (k, b)]
        exact evalSL2_denom_ne_zero_on_extDomainScaled hsep _ hz_ext
      cases b
      · rw [actInf_evalGen]
        simp only [evalGen, Bool.false_eq_true, ↓reduceIte, schottkyRadius] at hden_s ⊢
        have hzn_ne : z ≠ z_n := fun h0 => by
          change z ∈ closedBall z_k r_k at hz_mem
          rw [h0] at hz_mem
          exact refCenter_notMem_activeDisk D A hcard k hz_mem
        rw [act_genSL2_inv D A hcard k hzn_ne hden_s]
        have hσz_mem : circleInv z_n r_n z ∈ ball z_n r_n := by
          have hz_out : r_n < ‖z - z_n‖ := by
            simp only [schottkyCenter, schottkyRadius, Bool.false_eq_true, ↓reduceIte] at hz
            have htri := dist_triangle z_k z z_n
            rw [dist_comm z_k z] at htri; simp only [dist_eq_norm] at htri; linarith
          rw [mem_ball, dist_eq_norm]
          exact circleInv_maps_ext_to_int hrn_pos hz_out
        rw [mem_ball, dist_eq_norm] at hσz_mem
        have hσz_ne_zk : circleInv z_n r_n z ≠ z_k := by
          intro h0; rw [h0] at hσz_mem; linarith
        have hzn_ne_zk : z_n ≠ z_k := fun h0 => by
          have : d_k = 0 := by simp [d_k, h0]
          linarith
        rw [circleInv_sub_circleInv hσz_ne_zk hzn_ne_zk, norm_div, norm_mul, norm_mul,
          norm_neg, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg r_k), Complex.norm_conj,
          Complex.norm_conj, Complex.norm_conj, norm_sub_rev z_n z_k]
        have hσz_zk_ge : (7 / 8) * d_k ≤ ‖circleInv z_n r_n z - z_k‖ := by
          have htri := dist_triangle z_k (circleInv z_n r_n z) z_n
          rw [dist_comm z_k (circleInv z_n r_n z)] at htri
          simp only [dist_eq_norm] at htri; linarith
        have hnum_b : r_k ^ 2 * ‖z_n - circleInv z_n r_n z‖ ≤ r_k ^ 2 * r_n := by
          rw [norm_sub_rev]; exact mul_le_mul_of_nonneg_left hσz_mem.le (sq_nonneg r_k)
        have hden_b : (7 / 8) * d_k * d_k ≤ ‖circleInv z_n r_n z - z_k‖ * d_k :=
          mul_le_mul_of_nonneg_right hσz_zk_ge hdk_pos.le
        have hstep1 : r_k ^ 2 * ‖z_n - circleInv z_n r_n z‖ / (‖circleInv z_n r_n z - z_k‖ * d_k) ≤
            r_k ^ 2 * r_n / ((7 / 8) * d_k * d_k) :=
          div_le_div₀ (by positivity) hnum_b (by positivity) hden_b
        have hstep2 : r_k ^ 2 * r_n / ((7 / 8) * d_k * d_k) ≤ (1 / 2) * Real.sqrt ρ * r_k := by
          rw [div_le_iff₀ (by positivity)]
          have h1 : r_k * r_n ≤ (Real.sqrt ρ / 32) * d_k ^ 2 := by
            have := mul_le_mul hrk_ρ hrn_8 hrn_pos.le (by positivity)
            linarith
          have h2 : r_k ^ 2 * r_n ≤ (Real.sqrt ρ / 32) * d_k ^ 2 * r_k := by
            have := mul_le_mul_of_nonneg_left h1 hrk_pos.le
            linarith
          have h3 : 0 < Real.sqrt ρ * d_k ^ 2 * r_k := by positivity
          linarith
        rw [norm_sub_rev (circleInv z_n r_n z) z_n]
        exact hstep1.trans hstep2
      · rw [actInf_evalGen]
        simp only [evalGen, ↓reduceIte, schottkyRadius] at hden_s ⊢
        have hz_ref := refImage_subset_ball_ref D A hcard k hz_mem
        rw [mem_ball, dist_eq_norm] at hz_ref
        have hzk_ne : z ≠ z_k := fun h0 => by
          rw [h0] at hz_ref; change ‖z_k - z_n‖ < r_n at hz_ref; linarith
        rw [act_genSL2 D A hcard k hzk_ne hden_s]
        have hz_zk_ge : (7 / 8) * d_k ≤ ‖z - z_k‖ := by
          have htri := dist_triangle z_k z z_n
          rw [dist_comm z_k z] at htri; simp only [dist_eq_norm] at htri; linarith
        have hσk_le : ‖circleInv z_k r_k z - z_k‖ ≤ r_k ^ 2 / ((7 / 8) * d_k) := by
          rw [norm_circleInv_sub]
          exact div_le_div_of_nonneg_left (sq_nonneg r_k) (by positivity) hz_zk_ge
        have hσk_lt : ‖circleInv z_k r_k z - z_k‖ < r_k :=
          circleInv_maps_ext_to_int hrk_pos (by linarith)
        have hσk_ne_zn : circleInv z_k r_k z ≠ z_n := fun h0 => by
          rw [h0, norm_sub_rev] at hσk_lt; linarith
        have hzk_ne_zn : z_k ≠ z_n := sub_ne_zero.mp (norm_ne_zero_iff.mp hdk_pos.ne')
        rw [circleInv_sub_circleInv hσk_ne_zn hzk_ne_zn, norm_div, norm_mul, norm_mul,
          norm_neg, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg r_n), Complex.norm_conj,
          Complex.norm_conj, Complex.norm_conj]
        have hσk_zn_ge : (7 / 8) * d_k ≤ ‖circleInv z_k r_k z - z_n‖ := by
          have htri := dist_triangle z_k (circleInv z_k r_k z) z_n
          rw [dist_comm z_k (circleInv z_k r_k z)] at htri
          simp only [dist_eq_norm] at htri; linarith
        have hstep1 : r_n ^ 2 * ‖circleInv z_k r_k z - z_k‖ / (‖circleInv z_k r_k z - z_n‖ * d_k) ≤
            r_n ^ 2 * (r_k ^ 2 / ((7 / 8) * d_k)) / ((7 / 8) * d_k * d_k) :=
          div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hσk_le (sq_nonneg r_n))
            (by positivity) (mul_le_mul_of_nonneg_right hσk_zn_ge hdk_pos.le)
        have hR'_ge : r_n ^ 2 * r_k / d_k ^ 2 ≤ refImageRadius D A hcard k := by
          change _ ≤ r_n ^ 2 * r_k / (d_k ^ 2 - r_k ^ 2)
          exact div_le_div_of_nonneg_left (by positivity)
            (center_dist_sq_sub_radius_sq_pos D A hcard k) (by nlinarith)
        have hstep2 : r_n ^ 2 * (r_k ^ 2 / ((7 / 8) * d_k)) / ((7 / 8) * d_k * d_k) ≤
            (1 / 2) * Real.sqrt ρ * (r_n ^ 2 * r_k / d_k ^ 2) := by
          have hrew : r_n ^ 2 * (r_k ^ 2 / ((7 / 8) * d_k)) / ((7 / 8) * d_k * d_k) =
              (64 / 49) * (r_k / d_k) * (r_n ^ 2 * r_k / d_k ^ 2) := by
            field_simp [hdk_pos.ne']; ring
          rw [hrew]
          have hrat : (64 / 49) * (r_k / d_k) ≤ (1 / 2) * Real.sqrt ρ := by
            have h1 : r_k / d_k ≤ Real.sqrt ρ / 4 := (div_le_iff₀ hdk_pos).mpr hrk_ρ
            linarith
          exact mul_le_mul_of_nonneg_right hrat (by positivity)
        exact (hstep1.trans hstep2).trans (mul_le_mul_of_nonneg_left hR'_ge (by positivity))
    calc
      ‖(evalGen D A hcard s₀).act z - actInf (evalGen D A hcard s₀)‖ /
          ‖z - (evalGen D A hcard s₀).act z‖
          ≤ ((1 / 2) * Real.sqrt ρ * schottkyRadius D A hcard s₀) /
              ((1 / 4) * schottkyRadius D A hcard s₀) :=
            div_le_div₀ (by positivity) hnum_le (by positivity) hden_ge
      _ = 2 * Real.sqrt ρ := by field_simp [hR0_pos.ne']; ring
  constructor
  · intro hlen1
    cases hγ1 : γ.1 with
    | nil => simp [SWord.length, hγ1] at hlen1
    | cons s rest =>
      cases hrest : rest with
      | cons _ _ => simp [SWord.length, hγ1, hrest] at hlen1
      | nil =>
        have hγ_eq : γ = SWord.ofGen s := Subtype.ext (by simp [hγ1, hrest])
        subst hγ_eq
        by_cases hss : s = s₀
        · subst hss; exact hlen1_self
        · by_cases hsi : s = s₀.inv
          · subst hsi
            have hinv_eq : (SWord.ofGen s₀.inv)⁻¹ = SWord.ofGen s₀ := by
              rw [SWord.ofGen_inv, SignedGen.inv_inv]
            rw [← omegaInfFactor_inv D A hcard hγ
              (evalSL2_denom_ne_zero_on_extDomainScaled hsep _ hz_ext)
              (evalSL2_denom_ne_zero_on_extDomainScaled hsep _ hz_ext), hinv_eq]
            exact hlen1_self
          · have hzz : z ≠ (evalSL2 D A hcard (SWord.ofGen s)).act z :=
              sub_act_ne_zero_on_extDomainScaled hsep hγ hz_ext
            rw [omegaInfFactor_sub_one D A hcard hzz, norm_div, evalSL2_ofGen]
            have hz_not_si : z ∉ schottkyDisk D A hcard s.inv :=
              Set.disjoint_left.mp (schottkyDisk_disjoint D A hcard
                (fun h => hsi (SignedGen.eq_inv_iff.mp h).symm)) hz_mem
            have hact_mem : (evalGen D A hcard s).act z ∈ schottkyDisk D A hcard s :=
              ball_subset_closedBall (evalGen_maps_compl_to_ball D A hcard s hz_not_si)
            have hinf_mem : actInf (evalGen D A hcard s) ∈ schottkyDisk D A hcard s :=
              ball_subset_closedBall (actInf_evalGen_mem_schottkyBall D A hcard s)
            have hnum_le : ‖(evalGen D A hcard s).act z - actInf (evalGen D A hcard s)‖ ≤
                2 * schottkyRadius D A hcard s := by
              rw [schottkyDisk, mem_closedBall, dist_eq_norm] at hact_mem hinf_mem
              have htri := dist_triangle ((evalGen D A hcard s).act z) (schottkyCenter D A hcard s)
                (actInf (evalGen D A hcard s))
              rw [dist_comm (schottkyCenter D A hcard s) (actInf (evalGen D A hcard s))] at htri
              simp only [dist_eq_norm] at htri; linarith
            have hdist := schottkyRadius_le_sqrt_rho_mul_dist hsep hss hact_mem hz_mem
            have hden_pos : 0 < ‖z - (evalGen D A hcard s).act z‖ :=
              norm_pos_iff.mpr (sub_ne_zero.mpr (by simpa [evalSL2_ofGen] using hzz))
            rw [div_le_iff₀ hden_pos]
            linarith
  · intro hlen2
    rcases List.eq_nil_or_concat γ.1 with hnil | ⟨pref, s_last, hγ_cat⟩
    · exact absurd ((SWord.eq_one_iff_val_nil γ).mpr hnil) hγ
    · rw [List.concat_eq_append] at hγ_cat
      have hpref_len : pref.length = γ.length - 1 := by
        have hlen_eq : γ.length = pref.length + 1 := by simp [SWord.length, hγ_cat]
        omega
      have hpref_ne : pref ≠ [] := by
        intro h0; rw [h0] at hpref_len; simp at hpref_len; omega
      obtain ⟨s₁, hhead_p⟩ := Option.ne_none_iff_exists'.mp (List.head?_eq_none_iff.not.mpr hpref_ne)
      obtain ⟨s_prev, hlast_p⟩ := Option.ne_none_iff_exists'.mp (List.getLast?_eq_none_iff.not.mpr hpref_ne)
      have hred_cat : IsReduced (pref ++ [s_last]) := hγ_cat ▸ γ.2
      have hred_p : IsReduced pref := isReduced_left_of_append hred_cat
      have hne_prev : s_prev ≠ s_last.inv := isReduced_boundary_of_append hred_cat hlast_p rfl
      have hne_slast : s_last ≠ s_prev.inv := fun h => hne_prev (SignedGen.eq_inv_iff.mp h).symm
      have hsl_mem : (evalGen D A hcard s_last).denom z ≠ 0 ∧
          (evalGen D A hcard s_last).act z ∈ schottkyDisk D A hcard s_last := by
        by_cases hlast_eq : s_last = s₀.inv
        · subst hlast_eq; exact ⟨hz_bdry.2.1, hz_bdry.2.2⟩
        · have hz_not : z ∉ schottkyDisk D A hcard s_last.inv :=
            Set.disjoint_left.mp (schottkyDisk_disjoint D A hcard
              (fun h => hlast_eq (SignedGen.eq_inv_iff.mp h).symm)) hz_mem
          exact ⟨evalGen_denom_ne_zero_of_notMem D A hcard s_last hz_not,
            ball_subset_closedBall (evalGen_maps_compl_to_ball D A hcard s_last hz_not)⟩
      have hinf_sl : actInf (evalGen D A hcard s_last) ∈ schottkyDisk D A hcard s_last :=
        ball_subset_closedBall (actInf_evalGen_mem_schottkyBall D A hcard s_last)
      have heval : evalSL2 D A hcard γ = evalList D A hcard pref * evalGen D A hcard s_last := by
        simp only [evalSL2, hγ_cat, evalList_append_eq]; simp [evalList]
      have hc_sl : (evalGen D A hcard s_last).c ≠ 0 := by
        rw [← evalSL2_ofGen D A hcard s_last]
        exact evalSL2_c_ne_zero D A hcard (by intro h; have := congrArg Subtype.val h; simp at this)
      have hinf_not : actInf (evalGen D A hcard s_last) ∉ schottkyDisk D A hcard s_prev.inv :=
        Set.disjoint_left.mp (schottkyDisk_disjoint D A hcard hne_slast) hinf_sl
      have hden_p_inf : (evalList D A hcard pref).denom (actInf (evalGen D A hcard s_last)) ≠ 0 :=
        (evalList_ping_pong D A hcard pref s₁ s_prev hred_p hhead_p hlast_p hinf_not).1
      have hact_eq : (evalSL2 D A hcard γ).act z =
          (evalList D A hcard pref).act ((evalGen D A hcard s_last).act z) := by
        rw [heval, MobiusSL2.act_mul _ _ hsl_mem.1]
      have hinf_eq : actInf (evalSL2 D A hcard γ) =
          (evalList D A hcard pref).act (actInf (evalGen D A hcard s_last)) := by
        rw [heval]; exact (actInf_mul _ _ hc_sl hden_p_inf).2
      have hnum_le : ‖(evalSL2 D A hcard γ).act z - actInf (evalSL2 D A hcard γ)‖ ≤
          2 * schottkyRadius D A hcard s₁ * ρ ^ (γ.length - 1) := by
        rw [hact_eq, hinf_eq, ← hpref_len]
        exact norm_evalList_act_sub_act_of_mem_disk hsep hred_p hhead_p hlast_p hne_slast
          hsl_mem.2 hinf_sl
      have hact34 : (evalSL2 D A hcard γ).act z ∈
          closedBall (schottkyCenter D A hcard s₁) ((3 / 4) * schottkyRadius D A hcard s₁) := by
        rw [hact_eq]
        let γ_p : SWord (A.card - 1) := ⟨pref, hred_p⟩
        exact evalSL2_maps_other_disk_to_scaled hsep (γ := γ_p) hhead_p hlast_p hne_slast hsl_mem.2
      have hden_ge : (1 / 4) * schottkyRadius D A hcard s₁ ≤ ‖z - (evalSL2 D A hcard γ).act z‖ := by
        rw [mem_closedBall, dist_eq_norm] at hact34
        have hz_ge_R1 : schottkyRadius D A hcard s₁ ≤ ‖z - schottkyCenter D A hcard s₁‖ := by
          by_cases h1 : s₁ = s₀
          · subst h1; exact hz.ge
          · have hnot : z ∉ ball (schottkyCenter D A hcard s₁) (schottkyRadius D A hcard s₁) := fun hb =>
              Set.disjoint_left.mp (schottkyDisk_disjoint D A hcard h1) (ball_subset_closedBall hb) hz_mem
            simpa [mem_ball, dist_eq_norm] using hnot
        have htri := dist_triangle z ((evalSL2 D A hcard γ).act z) (schottkyCenter D A hcard s₁)
        simp only [dist_eq_norm] at htri
        linarith
      have hzz : z ≠ (evalSL2 D A hcard γ).act z := sub_act_ne_zero_on_extDomainScaled hsep hγ hz_ext
      rw [omegaInfFactor_sub_one D A hcard hzz, norm_div]
      have hR1_pos := schottkyRadius_pos D A hcard s₁
      calc
        ‖(evalSL2 D A hcard γ).act z - actInf (evalSL2 D A hcard γ)‖ /
            ‖z - (evalSL2 D A hcard γ).act z‖
            ≤ (2 * schottkyRadius D A hcard s₁ * ρ ^ (γ.length - 1)) /
                ((1 / 4) * schottkyRadius D A hcard s₁) :=
              div_le_div₀ (mul_nonneg (by positivity) (pow_nonneg hsep.rho_pos.le _))
                hnum_le (by positivity) hden_ge
        _ = 8 * ρ ^ (γ.length - 1) := by field_simp [hR1_pos.ne']; ring


/-- Uniform boundary factor bound for `burnsideFactor k ζ η - 1` on `∂D_k` for `η ≠ 1`. -/
lemma norm_burnsideFactor_sub_one_on_bdry {n : ℕ} {D : DiskFamily n} {A : Finset (Fin n)}
    {hcard : 2 ≤ A.card} {ρ : ℝ} (hsep : IsSchottkySeparated D A hcard ρ)
    (k : Fin (A.card - 1)) {ζ : ℂ}
    (hζ : ‖ζ - D.center (activeIdx A hcard k)‖ = D.radius (activeIdx A hcard k))
    {η : RightCosetRep (A.card - 1) k} (hη : η ≠ RightCosetRep.one k) :
    (η.1.length = 1 → ‖burnsideFactor D A hcard k ζ η - 1‖ ≤ 2 * Real.sqrt ρ) ∧
    (2 ≤ η.1.length → ‖burnsideFactor D A hcard k ζ η - 1‖ ≤ 8 * ρ ^ (η.1.length - 1)) := by
  have hζ_bdry : ‖ζ - schottkyCenter D A hcard (k, false)‖ = schottkyRadius D A hcard (k, false) := by
    simpa [schottkyCenter, schottkyRadius] using hζ
  have hζ_ext : ζ ∈ extDomainScaled D A hcard (7 / 8) :=
    (mem_extDomainScaled_and_evalGen_of_bdry D A hcard (k, false) hζ_bdry).1
  have hζ_mem : ζ ∈ schottkyDisk D A hcard (k, false) := by
    simp only [schottkyDisk, mem_closedBall, dist_eq_norm, hζ_bdry, le_refl]
  have hη1 : η.1 ≠ 1 := fun h => hη (Subtype.ext h)
  have hne_att : ζ ≠ (evalSL2 D A hcard η.1).act (attPt D A hcard k) :=
    (ne_poles_of_mem_extDomainScaled hsep k η (extDomainScaled_78_subset_34 D A hcard hζ_ext)).2
  have hrep_mem : repPt D A hcard k ∈ schottkyDisk D A hcard (k, false) :=
    closedBall_subset_closedBall (by nlinarith [schottkyRadius_pos D A hcard (k, false)])
      (repPt_mem_scaled_disk hsep k)
  have hatt_mem : attPt D A hcard k ∈ schottkyDisk D A hcard (k, true) :=
    closedBall_subset_closedBall (by nlinarith [schottkyRadius_pos D A hcard (k, true)])
      (attPt_mem_scaled_disk hsep k)
  constructor
  · intro hlen1
    cases hηv : η.1.1 with
    | nil => simp [SWord.length, hηv] at hlen1
    | cons s rest =>
      cases hrest : rest with
      | cons _ _ => simp [SWord.length, hηv, hrest] at hlen1
      | nil =>
        have hs_ne_k : s.1 ≠ k := η.last_fst_ne (by simp [hηv, hrest])
        have hs_ne_kf : s ≠ (k, false) := fun h => hs_ne_k (by rw [h])
        have hsi_ne_kf : s.inv ≠ (k, false) := fun h => hs_ne_k (by
          have := congrArg Prod.fst h; simpa [SignedGen.inv] using this)
        have hsi_ne_kt : s.inv ≠ (k, true) := fun h => hs_ne_k (by
          have := congrArg Prod.fst h; simpa [SignedGen.inv] using this)
        have heval : evalSL2 D A hcard η.1 = evalGen D A hcard s := by
          simp [evalSL2, hηv, hrest, evalList]
        have hrep_not : repPt D A hcard k ∉ schottkyDisk D A hcard s.inv :=
          Set.disjoint_left.mp (schottkyDisk_disjoint D A hcard hsi_ne_kf.symm) hrep_mem
        have hatt_not : attPt D A hcard k ∉ schottkyDisk D A hcard s.inv :=
          Set.disjoint_left.mp (schottkyDisk_disjoint D A hcard hsi_ne_kt.symm) hatt_mem
        have hact_rep : (evalGen D A hcard s).act (repPt D A hcard k) ∈ schottkyDisk D A hcard s :=
          ball_subset_closedBall (evalGen_maps_compl_to_ball D A hcard s hrep_not)
        have hact_att : (evalGen D A hcard s).act (attPt D A hcard k) ∈ schottkyDisk D A hcard s :=
          ball_subset_closedBall (evalGen_maps_compl_to_ball D A hcard s hatt_not)
        rw [burnsideFactor_sub_one D A hcard k η hne_att, heval, norm_div]
        have hnum_le : ‖(evalGen D A hcard s).act (attPt D A hcard k) -
            (evalGen D A hcard s).act (repPt D A hcard k)‖ ≤ 2 * schottkyRadius D A hcard s := by
          rw [schottkyDisk, mem_closedBall, dist_eq_norm] at hact_rep hact_att
          have htri := dist_triangle ((evalGen D A hcard s).act (attPt D A hcard k))
            (schottkyCenter D A hcard s) ((evalGen D A hcard s).act (repPt D A hcard k))
          rw [dist_comm (schottkyCenter D A hcard s)] at htri
          simp only [dist_eq_norm] at htri; linarith
        have hdist := schottkyRadius_le_sqrt_rho_mul_dist hsep hs_ne_kf hact_att hζ_mem
        have hden_pos : 0 < ‖ζ - (evalGen D A hcard s).act (attPt D A hcard k)‖ :=
          norm_pos_iff.mpr (sub_ne_zero.mpr (by simpa [heval] using hne_att))
        rw [div_le_iff₀ hden_pos]
        linarith
  · intro hlen2
    rcases List.eq_nil_or_concat η.1.1 with hnil | ⟨pref, s_last, hη_cat⟩
    · exact absurd ((SWord.eq_one_iff_val_nil η.1).mpr hnil) hη1
    · rw [List.concat_eq_append] at hη_cat
      have hpref_len : pref.length = η.1.length - 1 := by
        have hlen_eq : η.1.length = pref.length + 1 := by simp [SWord.length, hη_cat]
        omega
      have hpref_ne : pref ≠ [] := by
        intro h0; rw [h0] at hpref_len; simp at hpref_len; omega
      obtain ⟨s₁, hhead_p⟩ := Option.ne_none_iff_exists'.mp (List.head?_eq_none_iff.not.mpr hpref_ne)
      obtain ⟨s_prev, hlast_p⟩ := Option.ne_none_iff_exists'.mp (List.getLast?_eq_none_iff.not.mpr hpref_ne)
      have hred_cat : IsReduced (pref ++ [s_last]) := hη_cat ▸ η.1.2
      have hred_p : IsReduced pref := isReduced_left_of_append hred_cat
      have hne_prev : s_prev ≠ s_last.inv := isReduced_boundary_of_append hred_cat hlast_p rfl
      have hne_slast : s_last ≠ s_prev.inv := fun h => hne_prev (SignedGen.eq_inv_iff.mp h).symm
      have hsl_ne_k : s_last.1 ≠ k := η.last_fst_ne (by
        rw [hη_cat, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]; rfl)
      have hsi_ne_kf : s_last.inv ≠ (k, false) := fun h => hsl_ne_k (by
        have := congrArg Prod.fst h; simpa [SignedGen.inv] using this)
      have hsi_ne_kt : s_last.inv ≠ (k, true) := fun h => hsl_ne_k (by
        have := congrArg Prod.fst h; simpa [SignedGen.inv] using this)
      have hrep_not : repPt D A hcard k ∉ schottkyDisk D A hcard s_last.inv :=
        Set.disjoint_left.mp (schottkyDisk_disjoint D A hcard hsi_ne_kf.symm) hrep_mem
      have hatt_not : attPt D A hcard k ∉ schottkyDisk D A hcard s_last.inv :=
        Set.disjoint_left.mp (schottkyDisk_disjoint D A hcard hsi_ne_kt.symm) hatt_mem
      have hden_rep := evalGen_denom_ne_zero_of_notMem D A hcard s_last hrep_not
      have hden_att := evalGen_denom_ne_zero_of_notMem D A hcard s_last hatt_not
      have hsl_rep : (evalGen D A hcard s_last).act (repPt D A hcard k) ∈ schottkyDisk D A hcard s_last :=
        ball_subset_closedBall (evalGen_maps_compl_to_ball D A hcard s_last hrep_not)
      have hsl_att : (evalGen D A hcard s_last).act (attPt D A hcard k) ∈ schottkyDisk D A hcard s_last :=
        ball_subset_closedBall (evalGen_maps_compl_to_ball D A hcard s_last hatt_not)
      have heval : evalSL2 D A hcard η.1 = evalList D A hcard pref * evalGen D A hcard s_last := by
        simp only [evalSL2, hη_cat, evalList_append_eq]; simp [evalList]
      have hact_rep : (evalSL2 D A hcard η.1).act (repPt D A hcard k) =
          (evalList D A hcard pref).act ((evalGen D A hcard s_last).act (repPt D A hcard k)) := by
        rw [heval, MobiusSL2.act_mul _ _ hden_rep]
      have hact_att : (evalSL2 D A hcard η.1).act (attPt D A hcard k) =
          (evalList D A hcard pref).act ((evalGen D A hcard s_last).act (attPt D A hcard k)) := by
        rw [heval, MobiusSL2.act_mul _ _ hden_att]
      have hnum_le : ‖(evalSL2 D A hcard η.1).act (attPt D A hcard k) -
          (evalSL2 D A hcard η.1).act (repPt D A hcard k)‖ ≤
          2 * schottkyRadius D A hcard s₁ * ρ ^ (η.1.length - 1) := by
        rw [hact_att, hact_rep, ← hpref_len]
        exact norm_evalList_act_sub_act_of_mem_disk hsep hred_p hhead_p hlast_p hne_slast
          hsl_att hsl_rep
      have hatt34 : (evalSL2 D A hcard η.1).act (attPt D A hcard k) ∈
          closedBall (schottkyCenter D A hcard s₁) ((3 / 4) * schottkyRadius D A hcard s₁) := by
        rw [hact_att]
        let γ_p : SWord (A.card - 1) := ⟨pref, hred_p⟩
        exact evalSL2_maps_other_disk_to_scaled hsep (γ := γ_p) hhead_p hlast_p hne_slast hsl_att
      have hden_ge : (1 / 4) * schottkyRadius D A hcard s₁ ≤
          ‖ζ - (evalSL2 D A hcard η.1).act (attPt D A hcard k)‖ := by
        rw [mem_closedBall, dist_eq_norm] at hatt34
        have hζ_ge_R1 : schottkyRadius D A hcard s₁ ≤ ‖ζ - schottkyCenter D A hcard s₁‖ := by
          by_cases h1 : s₁ = (k, false)
          · subst h1; exact hζ_bdry.ge
          · have hnot : ζ ∉ ball (schottkyCenter D A hcard s₁) (schottkyRadius D A hcard s₁) := fun hb =>
              Set.disjoint_left.mp (schottkyDisk_disjoint D A hcard h1) (ball_subset_closedBall hb) hζ_mem
            simpa [mem_ball, dist_eq_norm] using hnot
        have htri := dist_triangle ζ ((evalSL2 D A hcard η.1).act (attPt D A hcard k))
          (schottkyCenter D A hcard s₁)
        simp only [dist_eq_norm] at htri; linarith
      rw [burnsideFactor_sub_one D A hcard k η hne_att, norm_div]
      have hR1_pos := schottkyRadius_pos D A hcard s₁
      calc
        ‖(evalSL2 D A hcard η.1).act (attPt D A hcard k) -
            (evalSL2 D A hcard η.1).act (repPt D A hcard k)‖ /
            ‖ζ - (evalSL2 D A hcard η.1).act (attPt D A hcard k)‖
            ≤ (2 * schottkyRadius D A hcard s₁ * ρ ^ (η.1.length - 1)) /
                ((1 / 4) * schottkyRadius D A hcard s₁) :=
              div_le_div₀ (mul_nonneg (by positivity) (pow_nonneg hsep.rho_pos.le _))
                hnum_le (by positivity) hden_ge
        _ = 8 * ρ ^ (η.1.length - 1) := by field_simp [hR1_pos.ne']; ring

/-- Quantitative sum bound over `SWord g` for any boundary-bounded nonnegative sequence. -/
lemma tsum_word_bdry_bound {n : ℕ} {D : DiskFamily n} {A : Finset (Fin n)}
    {hcard : 2 ≤ A.card} {ρ : ℝ} (hsep : IsSchottkySeparated D A hcard ρ)
    {a : SWord (A.card - 1) → ℝ} (ha_nn : ∀ γ, 0 ≤ a γ) (ha1 : a 1 = 0)
    (h1 : ∀ γ, γ.length = 1 → a γ ≤ 2 * Real.sqrt ρ)
    (h2 : ∀ γ, 2 ≤ γ.length → a γ ≤ 8 * ρ ^ (γ.length - 1)) :
    Summable a ∧
      ∑' γ : SWord (A.card - 1), a γ ≤
        4 * ((A.card - 1 : ℕ) : ℝ) * Real.sqrt ρ +
          32 * ((A.card - 1 : ℕ) : ℝ) * (2 * ((A.card - 1 : ℕ) : ℝ) - 1) * ρ := by
  let g : ℕ := A.card - 1
  have hg1 : 1 ≤ g := by omega
  let q : ℝ := (2 * (g : ℝ) - 1) * ρ
  have hq_nn : 0 ≤ q := by
    have hg_r : (1 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg1
    exact mul_nonneg (by linarith) hsep.rho_pos.le
  have hq_cast : ((2 * g - 1 : ℕ) : ℝ) = 2 * (g : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  have hq_half : q < 1 / 2 := by
    have hρ_le_sq : ρ ≤ Real.sqrt ρ := by
      have hlt := hsep.sqrt_rho_lt_half
      have hsq := Real.sq_sqrt hsep.rho_pos.le
      nlinarith [Real.sqrt_nonneg ρ]
    have hg_r : (1 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg1
    calc
      q = (2 * (g : ℝ) - 1) * ρ := rfl
      _ ≤ (2 * (g : ℝ) - 1) * Real.sqrt ρ := mul_le_mul_of_nonneg_left hρ_le_sq (by linarith)
      _ < 1 / 2 := hsep.rho_small
  let B : ℝ := 4 * (g : ℝ) * Real.sqrt ρ + 32 * (g : ℝ) * (2 * (g : ℝ) - 1) * ρ
  have hfin_le : ∀ F : Finset (SWord g), ∑ γ ∈ F, a γ ≤ B := by
    intro F
    let N : ℕ := F.sup SWord.length
    let U : Finset (SWord g) := (Finset.range (N + 1)).biUnion (SWord.wordsOfLength g)
    have hFU : F ⊆ U := fun γ hγ =>
      Finset.mem_biUnion.mpr ⟨γ.length,
        Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := SWord.length) hγ)),
        (SWord.mem_wordsOfLength_iff γ.length γ).mpr rfl⟩
    have hsum1 : ∑ γ ∈ F, a γ ≤ ∑ L ∈ Finset.range (N + 1), ∑ γ ∈ SWord.wordsOfLength g L, a γ := by
      calc
        ∑ γ ∈ F, a γ ≤ ∑ γ ∈ U, a γ :=
          Finset.sum_le_sum_of_subset_of_nonneg hFU (fun _ _ _ => ha_nn _)
        _ = ∑ L ∈ Finset.range (N + 1), ∑ γ ∈ SWord.wordsOfLength g L, a γ :=
          Finset.sum_biUnion fun L₁ _ L₂ _ hne => Finset.disjoint_left.mpr fun γ h₁ h₂ =>
            hne (by rw [SWord.mem_wordsOfLength_iff] at h₁ h₂; omega)
    have hlayer0 : ∑ γ ∈ SWord.wordsOfLength g 0, a γ = 0 := by
      refine Finset.sum_eq_zero fun γ hγ => ?_
      rw [SWord.mem_wordsOfLength_iff] at hγ
      have hγ1 : γ = 1 := (SWord.eq_one_iff_val_nil γ).mpr (List.eq_nil_of_length_eq_zero hγ)
      rw [hγ1, ha1]
    have hlayer1 : ∑ γ ∈ SWord.wordsOfLength g 1, a γ ≤ 4 * (g : ℝ) * Real.sqrt ρ := by
      have hcard1 : ((SWord.wordsOfLength g 1).card : ℝ) ≤ 2 * (g : ℝ) := by
        have hc := SWord.card_wordsOfLength_succ_le (g := g) 0
        simp only [pow_zero, mul_one] at hc
        exact_mod_cast hc
      calc
        ∑ γ ∈ SWord.wordsOfLength g 1, a γ
            ≤ ∑ _γ ∈ SWord.wordsOfLength g 1, (2 * Real.sqrt ρ) :=
              Finset.sum_le_sum fun γ hγ => h1 γ ((SWord.mem_wordsOfLength_iff 1 γ).mp hγ)
        _ = ((SWord.wordsOfLength g 1).card : ℝ) * (2 * Real.sqrt ρ) := by
              rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (2 * (g : ℝ)) * (2 * Real.sqrt ρ) :=
              mul_le_mul_of_nonneg_right hcard1 (by positivity)
        _ = 4 * (g : ℝ) * Real.sqrt ρ := by ring
    have hlayer_ge2 : ∀ m : ℕ, ∑ γ ∈ SWord.wordsOfLength g (m + 2), a γ ≤
        16 * (g : ℝ) * q ^ (m + 1) := by
      intro m
      have hcardm : ((SWord.wordsOfLength g (m + 2)).card : ℝ) ≤
          2 * (g : ℝ) * (2 * (g : ℝ) - 1) ^ (m + 1) := by
        have hc := SWord.card_wordsOfLength_succ_le (g := g) (m + 1)
        have hc' : ((SWord.wordsOfLength g (m + 2)).card : ℝ) ≤
            ((2 * g * (2 * g - 1) ^ (m + 1) : ℕ) : ℝ) := by exact_mod_cast hc
        push_cast [hq_cast] at hc'
        exact hc'
      calc
        ∑ γ ∈ SWord.wordsOfLength g (m + 2), a γ
            ≤ ∑ _γ ∈ SWord.wordsOfLength g (m + 2), (8 * ρ ^ (m + 1)) :=
              Finset.sum_le_sum fun γ hγ => by
                have hl := (SWord.mem_wordsOfLength_iff (m + 2) γ).mp hγ
                have h2' := h2 γ (by omega)
                simpa [hl] using h2'
        _ = ((SWord.wordsOfLength g (m + 2)).card : ℝ) * (8 * ρ ^ (m + 1)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (2 * (g : ℝ) * (2 * (g : ℝ) - 1) ^ (m + 1)) * (8 * ρ ^ (m + 1)) :=
              mul_le_mul_of_nonneg_right hcardm (mul_nonneg (by norm_num) (pow_nonneg hsep.rho_pos.le _))
        _ = 16 * (g : ℝ) * q ^ (m + 1) := by
              simp only [q, mul_pow]; ring
    have hgeom_sum : ∀ K : ℕ, ∑ m ∈ Finset.range K, 16 * (g : ℝ) * q ^ (m + 1) ≤
        32 * (g : ℝ) * (2 * (g : ℝ) - 1) * ρ := by
      intro K
      have hfac : ∑ m ∈ Finset.range K, 16 * (g : ℝ) * q ^ (m + 1) =
          16 * (g : ℝ) * q * ∑ m ∈ Finset.range K, q ^ m := by
        rw [Finset.mul_sum]; congr 1; funext m; rw [pow_succ']; ring
      rw [hfac]
      have hgs : ∑ m ∈ Finset.range K, q ^ m ≤ 2 := by
        have h1 : (1 - q) * ∑ m ∈ Finset.range K, q ^ m = 1 - q ^ K := by
          have := geom_sum_mul q K
          linarith
        have hqK : 0 ≤ q ^ K := pow_nonneg hq_nn K
        nlinarith
      have hmul := mul_le_mul_of_nonneg_left hgs (show 0 ≤ 16 * (g : ℝ) * q by positivity)
      calc
        16 * (g : ℝ) * q * ∑ m ∈ Finset.range K, q ^ m ≤ 16 * (g : ℝ) * q * 2 := hmul
        _ = 32 * (g : ℝ) * (2 * (g : ℝ) - 1) * ρ := by simp only [q]; ring
    cases hN : N with
    | zero =>
      rw [hN] at hsum1
      have h0 : ∑ L ∈ Finset.range (0 + 1), ∑ γ ∈ SWord.wordsOfLength g L, a γ = 0 := by
        simp [hlayer0]
      have hB_nn : 0 ≤ B := by
        have hg_r : (1 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg1
        have h2g : 0 ≤ 2 * (g : ℝ) - 1 := by linarith
        have h1_nn : 0 ≤ 4 * (g : ℝ) * Real.sqrt ρ := by positivity
        have h2_nn : 0 ≤ 32 * (g : ℝ) * (2 * (g : ℝ) - 1) * ρ :=
          mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg g)) h2g) hsep.rho_pos.le
        exact add_nonneg h1_nn h2_nn
      rw [h0] at hsum1
      linarith
    | succ K =>
      rw [hN] at hsum1
      have hdecomp : ∑ L ∈ Finset.range (K + 1 + 1), ∑ γ ∈ SWord.wordsOfLength g L, a γ =
          (∑ γ ∈ SWord.wordsOfLength g 0, a γ) +
          (∑ γ ∈ SWord.wordsOfLength g 1, a γ) +
          ∑ m ∈ Finset.range K, ∑ γ ∈ SWord.wordsOfLength g (m + 2), a γ := by
        rw [Finset.sum_range_succ', Finset.sum_range_succ']
        simp only [Nat.add_assoc]; ring
      have htail : ∑ m ∈ Finset.range K, ∑ γ ∈ SWord.wordsOfLength g (m + 2), a γ ≤
          32 * (g : ℝ) * (2 * (g : ℝ) - 1) * ρ :=
        (Finset.sum_le_sum fun m _ => hlayer_ge2 m).trans (hgeom_sum K)
      rw [hdecomp] at hsum1
      linarith
  have hsumm : Summable a := summable_of_sum_le (fun γ => ha_nn γ) hfin_le
  exact ⟨hsumm, hsumm.tsum_le_of_sum_le hfin_le⟩


/-- Helper: if `‖a - 1‖ ≤ 1/8`, `‖b - 1‖ ≤ 1/8`, `‖c - 1‖ ≤ 1/8`, then `(a / (b * c)).re > 0`. -/
private lemma tsum_comp_le_tsum_of_inj {α β : Type*} {f : β → ℝ} {g : α → β}
    (hf : Summable f) (hf_nn : ∀ b, 0 ≤ f b) (hg : Function.Injective g) :
    ∑' a, f (g a) ≤ ∑' b, f b := by
  classical
  refine (hf.comp_injective hg).tsum_le_of_sum_le fun F => ?_
  have h1 : ∑ a ∈ F, f (g a) = ∑ b ∈ F.image g, f b :=
    (Finset.sum_image (f := f) (fun x _ y _ h => hg h)).symm
  simpa only [Function.comp_apply, h1] using hf.sum_le_tsum (F.image g) (fun b _ => hf_nn b)

private lemma re_div_mul_pos_of_close_one {a b c : ℂ}
    (ha : ‖a - 1‖ ≤ 1 / 8) (hb : ‖b - 1‖ ≤ 1 / 8) (hc : ‖c - 1‖ ≤ 1 / 8) :
    0 < (a / (b * c)).re := by
  have hbc : ‖b * c - 1‖ ≤ 17 / 64 := by
    have hEq : b * c - 1 = (b - 1) * (c - 1) + (b - 1) + (c - 1) := by ring
    rw [hEq]
    have h1 := norm_add_le ((b - 1) * (c - 1) + (b - 1)) (c - 1)
    have h2 := norm_add_le ((b - 1) * (c - 1)) (b - 1)
    rw [norm_mul] at h2
    have h3 : ‖b - 1‖ * ‖c - 1‖ ≤ (1 / 8) * (1 / 8) :=
      mul_le_mul hb hc (norm_nonneg _) (by norm_num)
    linarith
  have hbc_ge : 2 / 3 ≤ ‖b * c‖ := by
    have htri := norm_sub_norm_le (1 : ℂ) (b * c)
    rw [norm_one, norm_sub_rev] at htri
    linarith
  have hbc_ne : b * c ≠ 0 := norm_pos_iff.mp (by linarith)
  have hq : ‖a / (b * c) - 1‖ < 1 := by
    rw [div_sub_one hbc_ne, norm_div]
    have hnum : ‖a - b * c‖ ≤ 25 / 64 := by
      have hEq : a - b * c = (a - 1) - (b * c - 1) := by ring
      rw [hEq]
      linarith [norm_sub_le (a - 1) (b * c - 1)]
    rw [div_lt_one (by linarith : 0 < ‖b * c‖)]
    linarith
  have hre : 1 - ‖a / (b * c) - 1‖ ≤ (a / (b * c)).re := by
    have h1 : |(a / (b * c) - 1).re| ≤ ‖a / (b * c) - 1‖ := Complex.abs_re_le_norm _
    rw [Complex.sub_re, Complex.one_re] at h1
    linarith [(abs_le.mp h1).1]
  linarith

/-- **Step D.3–D.4 (Exact `ω_∞` Shift Law with Negative-Trace Sign Pinning)**:
Under `IsSchottkySeparated D A hcard ρ` and `SignPinningSmall A ρ`, assuming
`burnsideExpP k (θ_k z) = μ_k * burnsideExpP k z` (`0 < μ_k`), the sign is uniquely pinned to
`+Real.sqrt μ_k`:
`ω_∞(θ_k ζ) = χ(θ_k, ζ) * √μ_k * burnsideExpP k ζ * ω_∞(ζ)`. -/
theorem omega_inf_sk_shift_exact {n : ℕ} {D : DiskFamily n} {A : Finset (Fin n)}
    {hcard : 2 ≤ A.card} {ρ : ℝ} (hsep : IsSchottkySeparated D A hcard ρ)
    (hsign : SignPinningSmall A ρ)
    (k : Fin (A.card - 1)) {μ_k : ℝ} (hμ_pos : 0 < μ_k)
    (hμ : ∀ z : ℂ, z ∈ extDomainScaled D A hcard (7 / 8) →
      (genSL2 D A hcard k).act z ∈ extDomainScaled D A hcard (7 / 8) →
      burnsideExpP D A hcard k ((genSL2 D A hcard k).act z) =
        (μ_k : ℂ) * burnsideExpP D A hcard k z)
    {ζ : ℂ} (hζ : ζ ∈ extDomainScaled D A hcard (7 / 8))
    (hθζ : (genSL2 D A hcard k).act ζ ∈ extDomainScaled D A hcard (7 / 8)) :
    omega_inf_sk D A hcard ((genSL2 D A hcard k).act ζ) =
      (genSL2 D A hcard k).chi ζ * (Real.sqrt μ_k : ℂ) *
        burnsideExpP D A hcard k ζ * omega_inf_sk D A hcard ζ := by
  obtain ⟨s, hs_sq, hinf_all, _⟩ := omega_inf_sk_shift_sq_const hsep k hμ_pos hμ
  -- Pin the sign of `s` at the canonical real-ray boundary point `ζ₀ = z_k + (r_k / d_k) * (z_k - z_n) ∈ ∂D_k`
  set z_k := D.center (activeIdx A hcard k)
  set r_k := D.radius (activeIdx A hcard k)
  set z_n := D.center (refIdx A hcard)
  set r_n := D.radius (refIdx A hcard)
  set d_k := ‖z_k - z_n‖
  have hrk_pos : 0 < r_k := D.radius_pos _
  have hrn_pos : 0 < r_n := D.radius_pos _
  have hdk_pos : 0 < d_k := center_dist_pos D A hcard k
  let ζ₀ : ℂ := z_k + ((r_k / d_k : ℝ) : ℂ) * (z_k - z_n)
  have hζ₀_bdry : ‖ζ₀ - z_k‖ = r_k := by
    simp only [ζ₀, add_sub_cancel_left, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (div_pos hrk_pos hdk_pos).le]
    exact div_mul_cancel₀ r_k hdk_pos.ne'
  have hζ₀_bdry_s : ‖ζ₀ - schottkyCenter D A hcard (k, false)‖ =
      schottkyRadius D A hcard (k, false) := by
    simpa [schottkyCenter, schottkyRadius] using hζ₀_bdry
  have hζ₀_info := mem_extDomainScaled_and_evalGen_of_bdry D A hcard (k, false) hζ₀_bdry_s
  have hζ₀_ext : ζ₀ ∈ extDomainScaled D A hcard (7 / 8) := hζ₀_info.1
  let ζ₀' : ℂ := (genSL2 D A hcard k).act ζ₀
  have hζ₀'_bdry_s : ‖ζ₀' - schottkyCenter D A hcard (k, true)‖ =
      schottkyRadius D A hcard (k, true) := by
    simp only [schottkyCenter, schottkyRadius, ↓reduceIte, ζ₀']
    have hzk_ne : ζ₀ ≠ z_k := fun h0 => by rw [h0, sub_self, norm_zero] at hζ₀_bdry; linarith
    have hden_ζ₀ : (genSL2 D A hcard k).denom ζ₀ ≠ 0 := by
      simpa [evalGen, SignedGen.inv] using hζ₀_info.2.1
    rw [act_genSL2 D A hcard k hzk_ne hden_ζ₀, circleInv_fix_boundary hrk_pos hζ₀_bdry]
    have hζ₀_ne_zn : ζ₀ ≠ z_n := fun h0 => by
      have hsep_kn := D.disjoint (activeIdx A hcard k) (refIdx A hcard) (activeIdx_ne_refIdx A hcard k)
      rw [h0, norm_sub_rev] at hζ₀_bdry
      rw [dist_eq_norm] at hsep_kn
      linarith
    have hEq := norm_circleInv_sub_refImageCenter_sq D A hcard k hζ₀_ne_zn
    rw [hζ₀_bdry, sub_self, mul_zero, sub_eq_zero] at hEq
    nlinarith [refImageRadius_pos D A hcard k,
      norm_nonneg (circleInv z_n r_n ζ₀ - refImageCenter D A hcard k)]
  have hζ₀'_ext : ζ₀' ∈ extDomainScaled D A hcard (7 / 8) :=
    (mem_extDomainScaled_and_evalGen_of_bdry D A hcard (k, true) hζ₀'_bdry_s).1
  -- 1. Exact positive real formula for `(genSL2 k).denom ζ₀`
  have hden_val : (genSL2 D A hcard k).denom ζ₀ = (((d_k + r_k) / r_n : ℝ) : ℂ) := by
    rw [genSL2_denom_eq]
    have hsub : ζ₀ - z_k = ((r_k / d_k : ℝ) : ℂ) * (z_k - z_n) := by simp [ζ₀]
    rw [hsub]
    have hmul_conj : starRingEnd ℂ (z_k - z_n) * (z_k - z_n) = ((d_k ^ 2 : ℝ) : ℂ) := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hnum : starRingEnd ℂ (z_k - z_n) * (((r_k / d_k : ℝ) : ℂ) * (z_k - z_n)) + ((r_k ^ 2 : ℝ) : ℂ) =
        (((r_k * (d_k + r_k) : ℝ)) : ℂ) := by
      calc
        starRingEnd ℂ (z_k - z_n) * (((r_k / d_k : ℝ) : ℂ) * (z_k - z_n)) + ((r_k ^ 2 : ℝ) : ℂ)
            = ((r_k / d_k : ℝ) : ℂ) * (starRingEnd ℂ (z_k - z_n) * (z_k - z_n)) + ((r_k ^ 2 : ℝ) : ℂ) := by ring
        _ = ((r_k / d_k : ℝ) : ℂ) * ((d_k ^ 2 : ℝ) : ℂ) + ((r_k ^ 2 : ℝ) : ℂ) := by rw [hmul_conj]
        _ = (((r_k / d_k) * d_k ^ 2 + r_k ^ 2 : ℝ) : ℂ) := by push_cast; rfl
        _ = (((r_k * (d_k + r_k) : ℝ)) : ℂ) := by
            congr 1; field_simp [hdk_pos.ne']
    rw [hnum]
    change (((r_k * (d_k + r_k) : ℝ)) : ℂ) / ((r_n * r_k : ℝ) : ℂ) = (((d_k + r_k) / r_n : ℝ) : ℂ)
    push_cast
    have hrk_c : (r_k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hrk_pos.ne'
    have hrn_c : (r_n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hrn_pos.ne'
    field_simp [hrk_c, hrn_c]
  -- 2. Exact positive real formula for `burnsideFactor k ζ₀ 1`
  have hbf1_val : burnsideFactor D A hcard k ζ₀ (RightCosetRep.one k) =
      (((1 + r_k / d_k - repParam D A hcard k) /
        (1 + r_k / d_k - attParam D A hcard k) : ℝ) : ℂ) := by
    simp only [burnsideFactor, RightCosetRep.one, evalSL2_one, MobiusSL2.act_one]
    have hζ₀_ray : ζ₀ = z_n + ((1 + r_k / d_k : ℝ) : ℂ) * (z_k - z_n) := by
      simp only [ζ₀]; push_cast; ring
    have hnum : ζ₀ - repPt D A hcard k =
        ((1 + r_k / d_k - repParam D A hcard k : ℝ) : ℂ) * (z_k - z_n) := by
      rw [hζ₀_ray]; simp only [repPt]; push_cast; ring
    have hden : ζ₀ - attPt D A hcard k =
        ((1 + r_k / d_k - attParam D A hcard k : ℝ) : ℂ) * (z_k - z_n) := by
      rw [hζ₀_ray]; simp only [attPt]; push_cast; ring
    have hdz : z_k - z_n ≠ 0 := norm_ne_zero_iff.mp hdk_pos.ne'
    rw [hnum, hden, mul_div_mul_right _ _ hdz]
    push_cast; rfl
  have hrep_lt : repParam D A hcard k < 1 := repParam_lt_one D A hcard k
  have hatt_lt : attParam D A hcard k < repParam D A hcard k := attParam_lt_repParam D A hcard k
  have hnum_bf_pos : 0 < 1 + r_k / d_k - repParam D A hcard k := by
    have : 0 < r_k / d_k := div_pos hrk_pos hdk_pos; linarith
  have hden_bf_pos : 0 < 1 + r_k / d_k - attParam D A hcard k := by linarith
  -- 3. Bound `‖omega_inf_sk ζ₀ - 1‖ ≤ 1/8`, `‖omega_inf_sk ζ₀' - 1‖ ≤ 1/8`, `‖burnsideExpP_rest - 1‖ ≤ 1/8`
  have hinf_close : ∀ (s₀ : SignedGen (A.card - 1)) (u : ℂ),
      ‖u - schottkyCenter D A hcard s₀‖ = schottkyRadius D A hcard s₀ →
      ‖omega_inf_sk D A hcard u - 1‖ ≤ 1 / 8 := by
    intro s₀ u hu
    have hu_ext := (mem_extDomainScaled_and_evalGen_of_bdry D A hcard s₀ hu).1
    let a : SWord (A.card - 1) → ℝ := fun γ =>
      if γ = 1 then 0 else ‖omegaInfFactor D A hcard u γ - 1‖
    have ha_bd := tsum_word_bdry_bound hsep (a := a)
      (fun γ => by simp only [a]; split_ifs; exact le_rfl; exact norm_nonneg _)
      (by simp [a])
      (fun γ hlen => by
        have hγ : γ ≠ 1 := fun h => by simp [h] at hlen
        simp only [a, hγ, ↓reduceIte]
        exact (norm_omegaInfFactor_sub_one_on_bdry hsep s₀ hu hγ).1 hlen)
      (fun γ hlen => by
        have hγ : γ ≠ 1 := fun h => by simp [h] at hlen
        simp only [a, hγ, ↓reduceIte]
        exact (norm_omegaInfFactor_sub_one_on_bdry hsep s₀ hu hγ).2 hlen)
    have hsub_le : ∑' γ : HalfSWord (A.card - 1), ‖omegaInfFactor D A hcard u γ.1 - 1‖ ≤ 1 / 32 := by
      have hcomp_eq : (fun γ : HalfSWord (A.card - 1) => ‖omegaInfFactor D A hcard u γ.1 - 1‖) =
          fun γ : HalfSWord (A.card - 1) => a γ.1 := by
        funext γ; simp [a, γ.2.1]
      rw [hcomp_eq]
      have hle_full : ∑' γ : HalfSWord (A.card - 1), a γ.1 ≤ ∑' γ : SWord (A.card - 1), a γ :=
        tsum_comp_le_tsum_of_inj ha_bd.1 (fun γ => by simp only [a]; split_ifs; exact le_rfl; exact norm_nonneg _)
          Subtype.val_injective
      exact hle_full.trans (ha_bd.2.trans hsign)
    have hprod_le := norm_tprod_sub_one_le (summable_omegaInfFactor_sub_one hsep hu_ext) hsub_le (by norm_num)
    simpa only [omega_inf_sk] using hprod_le.trans (by norm_num)
  have hclose_ζ₀ : ‖omega_inf_sk D A hcard ζ₀ - 1‖ ≤ 1 / 8 :=
    hinf_close (k, false) ζ₀ hζ₀_bdry_s
  have hclose_ζ₀' : ‖omega_inf_sk D A hcard ζ₀' - 1‖ ≤ 1 / 8 :=
    hinf_close (k, true) ζ₀' hζ₀'_bdry_s
  have hburn_split := tprod_split_single
    (summable_burnsideFactor_sub_one hsep k (extDomainScaled_78_subset_34 D A hcard hζ₀_ext))
    (RightCosetRep.one k)
  let B_rest : ℂ := ∏' η : {η : RightCosetRep (A.card - 1) k // η ≠ RightCosetRep.one k},
    burnsideFactor D A hcard k ζ₀ η.1
  have hclose_Brest : ‖B_rest - 1‖ ≤ 1 / 8 := by
    let a : SWord (A.card - 1) → ℝ := fun γ =>
      if h : γ ≠ 1 ∧ γ.1.getLast? ≠ some (k, true) ∧ γ.1.getLast? ≠ some (k, false) then
        ‖burnsideFactor D A hcard k ζ₀ ⟨γ, h.2⟩ - 1‖
      else 0
    have ha_bd := tsum_word_bdry_bound hsep (a := a)
      (fun γ => by simp only [a]; split_ifs; exact norm_nonneg _; exact le_rfl)
      (by simp [a])
      (fun γ hlen => by
        simp only [a]
        split_ifs with h
        · have hne_one : (⟨γ, h.2⟩ : RightCosetRep (A.card - 1) k) ≠ RightCosetRep.one k :=
            fun heq => h.1 (congrArg Subtype.val heq)
          exact (norm_burnsideFactor_sub_one_on_bdry hsep k hζ₀_bdry hne_one).1 hlen
        · positivity)
      (fun γ hlen => by
        simp only [a]
        split_ifs with h
        · have hne_one : (⟨γ, h.2⟩ : RightCosetRep (A.card - 1) k) ≠ RightCosetRep.one k :=
            fun heq => h.1 (congrArg Subtype.val heq)
          exact (norm_burnsideFactor_sub_one_on_bdry hsep k hζ₀_bdry hne_one).2 hlen
        · exact mul_nonneg (by norm_num) (pow_nonneg hsep.rho_pos.le _))
    have hsum_rest : Summable (fun η : {η : RightCosetRep (A.card - 1) k // η ≠ RightCosetRep.one k} =>
        ‖burnsideFactor D A hcard k ζ₀ η.1 - 1‖) :=
      (summable_burnsideFactor_sub_one hsep k (extDomainScaled_78_subset_34 D A hcard hζ₀_ext)).comp_injective
        Subtype.val_injective
    have hsub_le : ∑' η : {η : RightCosetRep (A.card - 1) k // η ≠ RightCosetRep.one k},
        ‖burnsideFactor D A hcard k ζ₀ η.1 - 1‖ ≤ 1 / 32 := by
      have hinj : Function.Injective
          (fun η : {η : RightCosetRep (A.card - 1) k // η ≠ RightCosetRep.one k} => η.1.1) :=
        Subtype.val_injective.comp Subtype.val_injective
      have hcomp_eq : (fun η : {η : RightCosetRep (A.card - 1) k // η ≠ RightCosetRep.one k} =>
            ‖burnsideFactor D A hcard k ζ₀ η.1 - 1‖) =
          fun η => a η.1.1 := by
        funext η
        have hcond : η.1.1 ≠ 1 ∧ η.1.1.1.getLast? ≠ some (k, true) ∧ η.1.1.1.getLast? ≠ some (k, false) :=
          ⟨fun h => η.2 (Subtype.ext h), η.1.2.1, η.1.2.2⟩
        simp [a, hcond]
      rw [hcomp_eq]
      have hle_full := tsum_comp_le_tsum_of_inj ha_bd.1
        (fun γ => by simp only [a]; split_ifs; exact norm_nonneg _; exact le_rfl) hinj
      exact hle_full.trans (ha_bd.2.trans hsign)
    have hprod_le := norm_tprod_sub_one_le hsum_rest hsub_le (by norm_num)
    exact hprod_le.trans (by norm_num)
  -- 4. Combine to show `0 < s.re`, pinning `s = +Real.sqrt μ_k`
  have hs_eq_at_ζ₀ := hinf_all ζ₀ hζ₀_ext hζ₀'_ext
  change omega_inf_sk D A hcard ζ₀' =
      (genSL2 D A hcard k).chi ζ₀ * s * burnsideExpP D A hcard k ζ₀ * omega_inf_sk D A hcard ζ₀ at hs_eq_at_ζ₀
  have hburn_eq : burnsideExpP D A hcard k ζ₀ =
      burnsideFactor D A hcard k ζ₀ (RightCosetRep.one k) * B_rest := hburn_split
  rw [hburn_eq] at hs_eq_at_ζ₀
  let P_pos : ℝ := ((d_k + r_k) / r_n) *
    ((1 + r_k / d_k - attParam D A hcard k) / (1 + r_k / d_k - repParam D A hcard k))
  have hP_pos : 0 < P_pos := by positivity
  have hs_formula : s = (P_pos : ℂ) *
      (omega_inf_sk D A hcard ζ₀' / (omega_inf_sk D A hcard ζ₀ * B_rest)) := by
    have hinf_ζ₀_ne : omega_inf_sk D A hcard ζ₀ ≠ 0 := omega_inf_sk_ne_zero hsep hζ₀_ext
    have hBrest_ne : B_rest ≠ 0 := by
      intro h0; rw [h0, zero_sub, norm_neg, norm_one] at hclose_Brest; linarith
    have hchi_inv : ((genSL2 D A hcard k).chi ζ₀)⁻¹ = (((d_k + r_k) / r_n : ℝ) : ℂ) := by
      change ((genSL2 D A hcard k).denom ζ₀)⁻¹⁻¹ = _
      rw [inv_inv, hden_val]
    have hbf1_ne : burnsideFactor D A hcard k ζ₀ (RightCosetRep.one k) ≠ 0 := by
      rw [hbf1_val]
      exact Complex.ofReal_ne_zero.mpr (div_pos hnum_bf_pos hden_bf_pos).ne'
    have hchi_ne : (genSL2 D A hcard k).chi ζ₀ ≠ 0 := by
      change ((genSL2 D A hcard k).denom ζ₀)⁻¹ ≠ 0
      rw [hden_val]
      exact inv_ne_zero (Complex.ofReal_ne_zero.mpr (div_pos (by linarith) hrn_pos).ne')
    have hs_div : s = omega_inf_sk D A hcard ζ₀' /
        ((genSL2 D A hcard k).chi ζ₀ * burnsideFactor D A hcard k ζ₀ (RightCosetRep.one k) *
          B_rest * omega_inf_sk D A hcard ζ₀) := by
      rw [eq_div_iff (mul_ne_zero (mul_ne_zero (mul_ne_zero hchi_ne hbf1_ne) hBrest_ne) hinf_ζ₀_ne)]
      linear_combination -hs_eq_at_ζ₀
    rw [hs_div]
    have hchi_eq : (genSL2 D A hcard k).chi ζ₀ = ((((d_k + r_k) / r_n : ℝ) : ℂ))⁻¹ := by
      rw [← hchi_inv, inv_inv]
    rw [hchi_eq, hbf1_val]
    simp only [P_pos, Complex.ofReal_mul, Complex.ofReal_div]
    have h1 : (((d_k + r_k) / r_n : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (div_pos (by linarith) hrn_pos).ne'
    have h2 : ((1 + r_k / d_k - repParam D A hcard k : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr hnum_bf_pos.ne'
    have h3 : ((1 + r_k / d_k - attParam D A hcard k : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr hden_bf_pos.ne'
    push_cast at h1 h2 h3 ⊢
    field_simp [h1, h2, h3, hBrest_ne, hinf_ζ₀_ne]
  have hs_re_pos : 0 < s.re := by
    rw [hs_formula, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    exact mul_pos hP_pos (re_div_mul_pos_of_close_one hclose_ζ₀' hclose_ζ₀ hclose_Brest)
  have hs_eq_sqrt : s = (Real.sqrt μ_k : ℂ) := by
    have hsq_eq : s ^ 2 = ((Real.sqrt μ_k : ℂ)) ^ 2 := by
      rw [hs_sq, ← Complex.ofReal_pow, Real.sq_sqrt hμ_pos.le]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq_eq with hpos | hneg
    · exact hpos
    · exfalso
      rw [hneg, Complex.neg_re, Complex.ofReal_re] at hs_re_pos
      linarith [Real.sqrt_pos.mpr hμ_pos]
  rw [← hs_eq_sqrt]
  exact hinf_all ζ hζ hθζ

/-- **Step D.4 (Exact `ω` Shift Law with Negative-Trace Sign Pinning)**:
`ω(θ_k ζ, w) = χ(θ_k, ζ) * √μ_k * (burnsideExpP k ζ / burnsideExpP k w) * ω(ζ, w)`. -/
theorem omega_sk_shift_exact {n : ℕ} {D : DiskFamily n} {A : Finset (Fin n)}
    {hcard : 2 ≤ A.card} {ρ : ℝ} (hsep : IsSchottkySeparated D A hcard ρ)
    (hsign : SignPinningSmall A ρ)
    (k : Fin (A.card - 1)) {μ_k : ℝ} (hμ_pos : 0 < μ_k)
    (hμ : ∀ z : ℂ, z ∈ extDomainScaled D A hcard (7 / 8) →
      (genSL2 D A hcard k).act z ∈ extDomainScaled D A hcard (7 / 8) →
      burnsideExpP D A hcard k ((genSL2 D A hcard k).act z) =
        (μ_k : ℂ) * burnsideExpP D A hcard k z)
    {ζ w : ℂ} (hζ : ζ ∈ extDomainScaled D A hcard (7 / 8))
    (hθζ : (genSL2 D A hcard k).act ζ ∈ extDomainScaled D A hcard (7 / 8))
    (hw : w ∈ extDomainScaled D A hcard (7 / 8)) :
    omega_sk D A hcard ((genSL2 D A hcard k).act ζ) w =
      (genSL2 D A hcard k).chi ζ * (Real.sqrt μ_k : ℂ) *
        (burnsideExpP D A hcard k ζ / burnsideExpP D A hcard k w) *
        omega_sk D A hcard ζ w := by
  have hrel := omega_sk_shift_eq_omega_inf_ratio hsep k hζ hθζ hw
  have hinf := omega_inf_sk_shift_exact hsep hsign k hμ_pos hμ hζ hθζ
  rw [hinf] at hrel
  have hinf_ζ : omega_inf_sk D A hcard ζ ≠ 0 := omega_inf_sk_ne_zero hsep hζ
  have hbw : burnsideExpP D A hcard k w ≠ 0 :=
    burnsideExpP_ne_zero hsep k (extDomainScaled_78_subset_34 D A hcard hw)
  have hcancel : omega_sk D A hcard ((genSL2 D A hcard k).act ζ) w * burnsideExpP D A hcard k w =
      (genSL2 D A hcard k).chi ζ * (Real.sqrt μ_k : ℂ) *
        burnsideExpP D A hcard k ζ * omega_sk D A hcard ζ w := by
    apply mul_right_cancel₀ hinf_ζ
    linear_combination hrel
  field_simp [hbw]
  linear_combination hcancel

/-- Boundary helper: every radial boundary point `ζ = radialPoint D (activeIdx k) θ 0` and its
image `(genSL2 k).act ζ` both lie in `extDomainScaled (7/8)`. -/
lemma radialPoint_and_act_genSL2_mem_extDomainScaled {n : ℕ} (D : DiskFamily n)
    (A : Finset (Fin n)) (hcard : 2 ≤ A.card) (k : Fin (A.card - 1)) (θ : ℝ) :
    radialPoint D (activeIdx A hcard k) θ 0 ∈ extDomainScaled D A hcard (7 / 8) ∧
    (genSL2 D A hcard k).act (radialPoint D (activeIdx A hcard k) θ 0) ∈
      extDomainScaled D A hcard (7 / 8) := by
  set ζ := radialPoint D (activeIdx A hcard k) θ 0
  have hζ_norm : ‖ζ - D.center (activeIdx A hcard k)‖ = D.radius (activeIdx A hcard k) := by
    simp [ζ, radialPoint, Real.norm_of_nonneg (D.radius_pos _).le]
  have hζ_bdry : ‖ζ - schottkyCenter D A hcard (k, false)‖ = schottkyRadius D A hcard (k, false) := by
    simpa [schottkyCenter, schottkyRadius] using hζ_norm
  have h1 := (mem_extDomainScaled_and_evalGen_of_bdry D A hcard (k, false) hζ_bdry).1
  refine ⟨h1, ?_⟩
  rw [act_genSL2_radialPoint]
  have hζ_ne_zn : ζ ≠ D.center (refIdx A hcard) := fun h0 => by
    have hsep_kn := D.disjoint (activeIdx A hcard k) (refIdx A hcard) (activeIdx_ne_refIdx A hcard k)
    rw [h0, norm_sub_rev] at hζ_norm
    rw [dist_eq_norm] at hsep_kn
    linarith [D.radius_pos (refIdx A hcard)]
  have hEq := norm_circleInv_sub_refImageCenter_sq D A hcard k hζ_ne_zn
  rw [hζ_norm, sub_self, mul_zero, sub_eq_zero] at hEq
  have hnorm' : ‖circleInv (D.center (refIdx A hcard)) (D.radius (refIdx A hcard)) ζ -
      schottkyCenter D A hcard (k, true)‖ = schottkyRadius D A hcard (k, true) := by
    simp only [schottkyCenter, schottkyRadius, ↓reduceIte]
    nlinarith [refImageRadius_pos D A hcard k,
      norm_nonneg (circleInv (D.center (refIdx A hcard)) (D.radius (refIdx A hcard)) ζ -
        refImageCenter D A hcard k)]
  exact (mem_extDomainScaled_and_evalGen_of_bdry D A hcard (k, true) hnorm').1

/-- Radial boundary specialization of `omega_inf_sk_shift_exact` ready for `SchottkyFayData`. -/
theorem omega_inf_sk_shift_radialPoint {n : ℕ} {D : DiskFamily n} {A : Finset (Fin n)}
    {hcard : 2 ≤ A.card} {ρ : ℝ} (hsep : IsSchottkySeparated D A hcard ρ)
    (hsign : SignPinningSmall A ρ)
    (k : Fin (A.card - 1)) (θ : ℝ) {μ_k : ℝ} (hμ_pos : 0 < μ_k)
    (hμ : ∀ z : ℂ, z ∈ extDomainScaled D A hcard (7 / 8) →
      (genSL2 D A hcard k).act z ∈ extDomainScaled D A hcard (7 / 8) →
      burnsideExpP D A hcard k ((genSL2 D A hcard k).act z) =
        (μ_k : ℂ) * burnsideExpP D A hcard k z) :
    let ζ := radialPoint D (activeIdx A hcard k) θ 0
    omega_inf_sk D A hcard ((genSL2 D A hcard k).act ζ) =
      (genSL2 D A hcard k).chi ζ * (Real.sqrt μ_k : ℂ) *
        burnsideExpP D A hcard k ζ * omega_inf_sk D A hcard ζ :=
  let hmem := radialPoint_and_act_genSL2_mem_extDomainScaled D A hcard k θ
  omega_inf_sk_shift_exact hsep hsign k hμ_pos hμ hmem.1 hmem.2

/-- Radial boundary specialization of `omega_sk_shift_exact` ready for `SchottkyFayData`. -/
theorem omega_sk_shift_radialPoint {n : ℕ} {D : DiskFamily n} {A : Finset (Fin n)}
    {hcard : 2 ≤ A.card} {ρ : ℝ} (hsep : IsSchottkySeparated D A hcard ρ)
    (hsign : SignPinningSmall A ρ)
    (k : Fin (A.card - 1)) (θ : ℝ) {μ_k : ℝ} (hμ_pos : 0 < μ_k)
    (hμ : ∀ z : ℂ, z ∈ extDomainScaled D A hcard (7 / 8) →
      (genSL2 D A hcard k).act z ∈ extDomainScaled D A hcard (7 / 8) →
      burnsideExpP D A hcard k ((genSL2 D A hcard k).act z) =
        (μ_k : ℂ) * burnsideExpP D A hcard k z)
    {w : ℂ} (hw : w ∈ extDomainScaled D A hcard (7 / 8)) :
    let ζ := radialPoint D (activeIdx A hcard k) θ 0
    omega_sk D A hcard ((genSL2 D A hcard k).act ζ) w =
      (genSL2 D A hcard k).chi ζ * (Real.sqrt μ_k : ℂ) *
        (burnsideExpP D A hcard k ζ / burnsideExpP D A hcard k w) *
        omega_sk D A hcard ζ w :=
  let hmem := radialPoint_and_act_genSL2_mem_extDomainScaled D A hcard k θ
  omega_sk_shift_exact hsep hsign k hμ_pos hμ hmem.1 hmem.2 hw

end AnalyticCapacitySubadditivity.SchottkyPrime
