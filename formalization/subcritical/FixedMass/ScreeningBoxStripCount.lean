import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Four-dimensional mesh boxes and their boundary strips. -/

open scoped BigOperators

noncomputable section
namespace FixedMass

def screeningBoxInterior (m s : ℕ) (i : Fin 4 → Fin m) : Prop :=
  ∀ j, s ≤ (i j).val ∧ (i j).val+s < m

instance (m s : ℕ) : DecidablePred (screeningBoxInterior m s) :=
  fun _ ↦ by unfold screeningBoxInterior; infer_instance

private def screeningBoxInteriorEquiv {m s : ℕ} (h : 2*s ≤ m) :
    (Fin 4 → Fin (m-2*s)) ≃ {i : Fin 4 → Fin m // screeningBoxInterior m s i} where
  toFun i := ⟨fun j ↦ ⟨(i j).val+s,by have := (i j).isLt; omega⟩,
    fun j ↦ by have := (i j).isLt; dsimp only; omega⟩
  invFun i j := ⟨(i.1 j).val-s,by have := i.2 j; omega⟩
  left_inv i := by
    funext j
    apply Fin.ext
    simp
  right_inv i := by
    apply Subtype.ext
    funext j
    apply Fin.ext
    have := (i.2 j).1
    dsimp only
    omega

theorem card_screeningBoxInterior {m s : ℕ} (h : 2*s ≤ m) :
    Fintype.card {i // screeningBoxInterior m s i} = (m-2*s)^4 := by
  rw [← Fintype.card_congr (screeningBoxInteriorEquiv h),Fintype.card_fun,Fintype.card_fin,Fintype.card_fin]

theorem card_screeningBoxStrip {m s : ℕ} (h : 2*s ≤ m) :
    Fintype.card {i // ¬ screeningBoxInterior m s i} = m^4-(m-2*s)^4 := by
  rw [Fintype.card_subtype_compl,card_screeningBoxInterior h,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin]

theorem card_screeningBoxStrip_le {m s : ℕ} (h : 2*s ≤ m) :
    (Fintype.card {i // ¬ screeningBoxInterior m s i} : ℝ) ≤ 8*(s : ℝ)*(m : ℝ)^3 := by
  let M := (m : ℝ)
  let S := (s : ℝ)
  let U := ((m-2*s : ℕ) : ℝ)
  have hM : 0 ≤ M := by dsimp only [M]; positivity
  have hS : 0 ≤ S := by dsimp only [S]; positivity
  have hU : 0 ≤ U := by dsimp only [U]; positivity
  have hUM : U ≤ M := by
    dsimp only [U,M]
    exact_mod_cast Nat.sub_le m (2*s)
  have hEq : M-U = 2*S := by
    dsimp only [M,U,S]
    rw [Nat.cast_sub h,Nat.cast_mul,Nat.cast_ofNat]
    ring
  have hCard : (Fintype.card {i // ¬ screeningBoxInterior m s i} : ℝ) = M^4-U^4 := by
    rw [card_screeningBoxStrip h,Nat.cast_sub (Nat.pow_le_pow_left (Nat.sub_le m (2*s)) 4)]
    simp only [M,U,Nat.cast_pow]
  have hSum : M^3 + M^2*U + M*U^2 + U^3 ≤ 4*M^3 := by
    have h₁ := mul_le_mul_of_nonneg_left hUM (sq_nonneg M)
    have h₂ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hU hUM 2) hM
    have h₃ := pow_le_pow_left₀ hU hUM 3
    nlinarith only [h₁,h₂,h₃]
  calc
    _ = (2*S)*(M^3+M^2*U+M*U^2+U^3) := by rw [hCard,← hEq]; ring
    _ ≤ (2*S)*(4*M^3) := mul_le_mul_of_nonneg_left hSum (by positivity)
    _ = _ := by dsimp only [M,S]; ring

theorem sum_screeningBoxStrip_le_weighted_fraction {m s : ℕ} (hm : 0 < m) (h : 2*s ≤ m)
    (w : (Fin 4 → Fin m) → ℝ) {v K : ℝ} (hv : 0 ≤ v) (hK : 0 ≤ K)
    (hLow : ∀ i, v ≤ w i) (hHigh : ∀ i, w i ≤ K*v) :
    (∑ i : {i // ¬ screeningBoxInterior m s i}, w i.1) ≤
      (8*K*(s : ℝ)/(m : ℝ)) * ∑ i, w i := by
  have hm₀ : 0 < (m : ℝ) := by exact_mod_cast hm
  have hOne : (m : ℝ)^4*v ≤ ∑ i, w i := by
    simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,nsmul_eq_mul] using
      Finset.sum_le_sum (s := Finset.univ) (fun i _ ↦ hLow i)
  calc
    _ ≤ (Fintype.card {i // ¬ screeningBoxInterior m s i} : ℝ)*(K*v) := by
      simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] using
        Finset.sum_le_sum (s := (Finset.univ : Finset {i // ¬screeningBoxInterior m s i}))
          (fun i _ ↦ hHigh i.1)
    _ ≤ (8*(s : ℝ)*(m : ℝ)^3)*(K*v) :=
      mul_le_mul_of_nonneg_right (card_screeningBoxStrip_le h) (by positivity)
    _ = (8*K*(s : ℝ)/(m : ℝ))*((m : ℝ)^4*v) := by field_simp [hm₀.ne']; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hOne (by positivity)

end FixedMass
