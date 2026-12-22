import Critical.AlarmColumnDiagonal
import Critical.AlarmColumnFilter

/-! Initial conditions for the projected two- and three-point transport.
Both are consequences of the actual cut law on the microscopic mesh. -/
noncomputable section
namespace Critical.Shield.Alarm
open Filter MeasureTheory ProbabilityTheory PAM4D FixedMass Seed Modes Method Readout Mass Set
open scoped FixedMass InnerProductSpace Topology
local instance colSeedsFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 920000

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop} {v : Visit (law P : Measure (Space Ω)) scope}
  {b : ℕ → Visit (law P : Measure (Space Ω)) scope}


namespace Mass
variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z} [IsProbabilityMeasure μ]
    {V U : Z → UnitTorusOperator}



def seedPrice (J C A : ℝ) := (1+J)*(C*A) + C^2*A + 6*(C*A)^2

theorem seedPrice_nonneg {J C A : ℝ} (hj : 0 ≤ J) (hc : 0 ≤ C) (ha : 0 ≤ A) :
    0 ≤ seedPrice J C A := by unfold seedPrice; positivity

theorem project_seed {x M K E α C J b n : ℝ}
    (h : StartColumn μ V x n M K E α) (hn : 1 ≤ n) (hk : 0 ≤ K) (he : 0 ≤ E)
    (hα : 0 < α) (d : SpatialCost (α/64) C) (hj : 1 ≤ J) (hu : LocalizedCost x J (diagonal x))
    (hv : coeff (twoAt μ V b x) 0 = 0)
    (a : RealAxis.HeatSymbol) {G : KineticMatrix}
    (hG : matrixCube G (1/8)) (ha : a.ω = matrixSymbol G) :
    let H := seedPrice J C (nearPrice M K E)/fourthRoot n
    LocalizedCost x (H/Real.sqrt n) (twoAt μ V b x) ∧
    volumeCost (threeAt μ V a b x x) ≤ radiusTime x * (H/n) := by
  intro H
  let A := nearPrice M K E
  let ρ := fourthRoot n
  have h₀ := zero_lt_one.trans_le hn
  have ht := Mass.pos x
  have hρ : 1 ≤ ρ := fourthRoot_ge hn
  have hρ' := zero_lt_one.trans_le hρ
  have hA : 0 ≤ A := nearPrice_nonneg h.fourth.bound hk he
  have hc := d.bound
  obtain ⟨h₂,h₃⟩ := h.costs hn hk he hα d
  obtain ⟨hb,hf⟩ := diagonal_remove h₂ hu (b := b) hv
  have hj' := zero_le_one.trans hj
  constructor
  · refine hf.mono ?_
    have ht' : (1+J)*(C*A) ≤ seedPrice J C A :=
      (le_add_of_nonneg_right (by positivity : 0 ≤ C^2*A)).trans
        (le_add_of_nonneg_right (by positivity))
    rw [← fourthRoot_two h₀]
    exact (show (1+J)*(C*A/ρ^3) = (1+J)*(C*A)/ρ/ρ^2 by ring).le.trans
      (div_le_div_of_nonneg_right (div_le_div_of_nonneg_right ht' hρ'.le) (sq_nonneg _))
  · have hb' : b^2 ≤ (C*A)^2 / ρ^5 := by
      rw [← sq_abs]
      refine (pow_le_pow_left₀ (abs_nonneg _) hb 2).trans ?_
      rw [div_pow,← pow_mul]
      exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
        (pow_le_pow_right₀ hρ (by decide : (5:ℕ) ≤ 3*2))
    have hh := mul_le_mul hb' (slot_cost a hG ha x x) (volumeCost_pos _)
      (by positivity : 0 ≤ (C*A)^2/ρ^5)
    let T := connectedThird μ V x
    let S := (↑(b^2):ℂ) • slot a x x
    have hg : volumeCost (-S) = b^2 * volumeCost (slot a x x) := by
      rw [← neg_one_smul ℂ S,volumeCost_smul,norm_neg,norm_one,one_mul]
      unfold S
      rw [volumeCost_smul,Complex.norm_real,Real.norm_of_nonneg (sq_nonneg _)]
    change volumeCost (T-S) ≤ _
    rw [sub_eq_add_neg]
    refine (volumeCost_add_le T (-S)).trans ?_
    rw [hg]
    refine (add_le_add h₃ hh).trans ?_
    have hu' : C^2*A + 6*(C*A)^2 ≤ seedPrice J C A := by
      unfold seedPrice
      linarith only [mul_nonneg (add_nonneg zero_le_one hj') (mul_nonneg hc hA)]
    have hi : H/n = seedPrice J C A / ρ^5 := by
      change (seedPrice J C A / ρ)/n = _
      rw [div_div,show ρ*n = ρ^5 by have hr : ρ^4 = n := fourthRoot_four h₀; rw [← hr]; ring]
    rw [hi]
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right hu' (pow_nonneg hρ'.le 5)) ht.le)
    unfold A ρ
    ring

end Mass

namespace Visit.Retained

theorem seeds_window
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (L B A : ℝ) (hmv : MovingProbes m) :
    ∃ R : ℝ, 0 ≤ R ∧
    ∀ᶠ n : ℝ in atTop, ∀ {scope : Course (Space Ω) m → Prop}
      {v : Visit (law P : Measure (Space Ω)) scope} (r : v.Retained)
      (_ : v.p.Origin W φ L B) {c : ℝ}, v.p.Born W φ L B c → n = v.p.i.length →
      v.p.i.strength ≤ 2*Real.pi → |c-1| * v.p.i.ε^2 * Real.sqrt n ≤ A →
      let x := r.logRadius 0
      LocalizedCost x (R/fourthRoot n/Real.sqrt n) (r.pairKernel x 0 x) ∧
      volumeCost (r.cubicKernel x 0 x) ≤ radiusTime x * (R/fourthRoot n/n) := by
  obtain ⟨M,K,E,α,hm,hk,he,hα,h⟩ := start_column_window W φ m L B A hmv
  obtain ⟨C,d⟩ := spatial_cost (show 0 < α/64 by positivity)
  obtain ⟨J,hj,hu⟩ := localized_diagonal
  refine ⟨seedPrice J C (nearPrice M K E),seedPrice_nonneg (zero_le_one.trans hj)
    d.bound (nearPrice_nonneg hm hk he),?_⟩
  filter_upwards [h,eventually_ge_atTop (1:ℝ)] with n h₀ hn
  intro scope v r hv c hb hl hs hc
  obtain ⟨G,hG,_,ha⟩ := hv.reference 0
  exact project_seed (h₀ r hv hb hl hs hc) hn hk he hα d hj (hu _)
    ((r.project_same hv (Nat.zero_le _) r.start_left _).1) v.p.a hG (by rw [ha]; rfl)

end Visit.Retained
end Critical.Shield.Alarm
