import Critical.TransitArcJetCommute

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body Collar
open scoped FixedMass NNReal InnerProductSpace ComplexConjugate ContDiff
local instance arcKineticGateInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 370000
local notation "State" => Trajectory.Body
local notation "H" => UnitTorusL2
local notation "D₀" => UnitTorusDomain

namespace Gauge
namespace JetCut

variable {k ε L R B : ℝ} {p : Shape k} {u u₀ v v₀ : D₀}

theorem separate (x : State) (hk : 0 ≤ k)
    (hu : Flat p u₀ 1) (hv : Flat p v₀ 0)
    (hu' : ‖(u:H)-(u₀:H)‖ ≤ ε) (hv' : ‖(v:H)-(v₀:H)‖ ≤ ε)
    (h₁ : ‖torusFreeGenerator 1 u‖ ≤ L) (h₂ : ‖torusFreeGenerator 1 v‖ ≤ L) :
    ‖⟪(u:H),kineticJet x v⟫_ℂ‖ ≤ (8+32*k)*‖kinetic x‖*L*ε := by
  have he := (norm_nonneg _).trans hu'
  have hl := (norm_nonneg _).trans h₁
  have h₃ : ‖kineticJet x u‖ ≤ 4*‖kinetic x‖*L :=
    (kineticJet_bound x u).trans (mul_le_mul_of_nonneg_left h₁ (by positivity))
  have h₄ : ‖kineticJet x v‖ ≤ 4*‖kinetic x‖*L :=
    (kineticJet_bound x v).trans (mul_le_mul_of_nonneg_left h₂ (by positivity))
  let a := ⟪(u:H)-(p.cut u:H),kineticJet x v⟫_ℂ
  let b := ⟪kineticJet x (p.cut u),(v:H)⟫_ℂ - ⟪kineticJet x u,(p.cut v:H)⟫_ℂ
  let c := ⟪kineticJet x u,(p.cut v:H)⟫_ℂ
  have hh : ⟪(u:H),kineticJet x v⟫_ℂ = a+(b+c) := by
    unfold a b c
    rw [inner_sub_left,sub_add_cancel,kinetic_symm,sub_add_cancel]
  have ha : ‖a‖ ≤ ε*(4*‖kinetic x‖*L) :=
    (norm_inner_le_norm _ _).trans (mul_le_mul (hu.inside hu') h₄ (norm_nonneg _) he)
  have hc : ‖c‖ ≤ 4*‖kinetic x‖*L*ε :=
    (norm_inner_le_norm _ _).trans (mul_le_mul h₃ (hv.outside hv') (norm_nonneg _) (by positivity))
  rw [hh]
  exact (norm_add_le a (b+c)).trans ((add_le_add ha ((norm_add_le b c).trans
    (add_le_add (commute x hk hu hv hu' hv' h₁ h₂) hc))).trans_eq (by ring))

theorem distant {a b : UnitTorus} (x : State) (hR : 0 < R) (hd : 257*R < dist a b)
    (d : Rings.Gate a (2*R) B)
    (hu : Screen.Supported u₀ (testing R a)) (hv : Screen.Supported v₀ (testing R b))
    (hu' : ‖(u:H)-(u₀:H)‖ ≤ ε) (hv' : ‖(v:H)-(v₀:H)‖ ≤ ε)
    (h₁ : ‖torusFreeGenerator 1 u‖ ≤ L) (h₂ : ‖torusFreeGenerator 1 v‖ ≤ L) :
    ‖⟪(u:H),kineticJet x v⟫_ℂ‖ ≤ (8+32*d.k)*‖kinetic x‖*L*ε := by
  refine separate (p:=d.p) x d.pos ?_ ?_ hu' hv' h₁ h₂
  · filter_upwards [hu] with y hy hn
    have hh := Metric.mem_closedBall.mp (show y ∈ testing R a from not_not.mp fun he => hn (hy he))
    have ht : dist y a < 2*R := by linarith only [hh,hR]
    filter_upwards [(continuous_id.dist (continuous_const (y:=a))).continuousAt.eventually_lt continuousAt_const ht]
      with z hz
    exact (d.inside z hz.le).1
  filter_upwards [hv] with y hy hn
  have hh := Metric.mem_closedBall.mp (show y ∈ testing R b from not_not.mp fun he => hn (hy he))
  have ht : 128*(2*R) < dist y a := by
    linarith only [hd,hh,dist_triangle a y b,dist_comm a y]
  filter_upwards [continuousAt_const.eventually_lt (continuous_id.dist (continuous_const (y:=a))).continuousAt ht]
    with z hz
  exact (d.outside z hz).1

end JetCut
end Gauge
end Critical.Shield.Method.Vary
