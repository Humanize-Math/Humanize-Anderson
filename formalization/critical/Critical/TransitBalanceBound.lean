import Critical.TransitBalanceScale

noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source.Mark
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method Set Mass
open scoped ENNReal FixedMass Topology InnerProductSpace NNReal
local instance transitBalanceBoundInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000
set_option maxRecDepth 3400


open Collar Scan
variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop} {v : Visit (law P : Measure (Space Ω)) scope}
  {j : ℕ} {x : ℝ}



theorem normalized_gap {A C d κ : ℝ} (ho : v.p.Origin W φ L B)
    (hj : v.j+1 = v.p.r.k) (hn : 1 ≤ v.p.i.length)
    (hx : |v.p.x| ≤ 1/Real.sqrt v.p.i.length)
    (hh : v.p.safe (law P : Measure (Space Ω)) v.j)
    (hk : Slope (10*q.setup.δ) κ) (hπ : 2*Real.pi*crossRadius v.p.r v.j ≤ 1)
    (h₁ : |initialJ v - 1| ≤ C*billJ v.p.i.length)
    (h₂ : jumpCost (full v) ≤ A*v.p.i.length*Real.exp (-(d*v.p.i.length))) :
    |v.p.massFactor P - v.p.quarter| ≤
      sideCost q L B A d C κ v.p.i.length + driftCost v / (β/6)^(1/4:ℝ) := by
  have hm := multiplier_min ho
  have hs : 0 < (β/6)^(1/4:ℝ) := Real.rpow_pos_of_pos (div_pos q.beta (by norm_num)) _
  have h₃ := quarter_error ho hj hn hx
  have he := last_change ho hk hj hπ hh
  have h₄ := (end_control ho).trans (add_le_add le_rfl h₂)
  rw [sideCost,add_assoc]
  refine (abs_sub_le _ (zeroMode v 0) _).trans (add_le_add he ?_)
  rw [← add_div,le_div_iff₀ hs,mul_comm]
  refine (mul_le_mul_of_nonneg_right hm (abs_nonneg _)).trans ?_
  rw [← abs_of_pos (hs.trans_le hm),← abs_mul,mul_sub]
  have ha := (abs_sub_le (initialJ v) 1 (multiplier v * v.p.quarter)).trans
    (add_le_add h₁ ((abs_sub_comm _ _).trans_le h₃))
  exact (abs_sub_le _ (initialJ v) _).trans ((add_le_add h₄ ha).trans_eq (by ring))

theorem normalized_price (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (L J : ℝ) (hb : 0 < B)
    (h : m.Profiles) (hmv : MovingProbes m) {ρ : ℝ} (hρ : ρ < 1/2) :
    ∀ᶠ n in atTop,
    ∀ {scope : Course (Space Ω) m → Prop} (v : Visit (law P : Measure (Space Ω)) scope),
      WideRecord W φ m L B J v.p → v.p.i.length = n → v.j+1 = v.p.r.k →
      |v.p.x| ≤ 1/Real.sqrt n → v.p.safe (law P : Measure (Space Ω)) v.j →
      n^ρ * |v.p.massFactor P - v.p.quarter| ≤
        1/32 + n^ρ*driftCost v / (β/6)^(1/4:ℝ) := by
  obtain ⟨κ,hk⟩ := Mass.slope (mul_pos (by norm_num : (0:ℝ) < 10) q.setup.pos)
  obtain ⟨A,d,_,hd,ha⟩ := earlier_fee q
  obtain ⟨C,_,hc⟩ := initial_fee W φ m L J hb h hmv
  obtain ⟨D,hfit⟩ := eventually_atTop.1 (fits q.setup (2*Real.pi))
  filter_upwards [eventually_ge_atTop (1:ℝ),eventually_ge_atTop (2*D),ha,hc,
    (side_cost q (L+1) B A C κ hρ hd).eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1/32))]
    with n hn hD hA hC hs
  intro scope v e heq hj hx hh
  subst n
  have ho := e.origin
  have hπ := (hfit v.p.N (by linarith only [hD,ho.high]) v.p.i ho.start.low).patch
    v.p.r _ v.inside
  have hu := normalized_gap ho hj hn hx hh hk hπ (hC v e rfl) (hA v ho hmv rfl)
  refine (mul_le_mul_of_nonneg_left hu (Real.rpow_nonneg v.p.i.length_pos.le ρ)).trans ?_
  rw [mul_add,← mul_div_assoc]
  exact add_le_add hs le_rfl

end Critical.Shield.Alarm.OffBall.Source.Mark

