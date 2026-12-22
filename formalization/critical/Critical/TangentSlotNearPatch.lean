import Critical.TangentSlotNearGreen
import Critical.TangentSlotNearBudget

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance slotNearPatchInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 2400000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
local notation "Input" => ℝ × State × State
namespace Gauge
namespace Room
open Shot Shot.Backheat



open RealAxis.HeatSymbol
local notation "H" => UnitTorusL2



theorem twin_patch (q : Plan β) :
    ∃ C γ : ℝ, 0 ≤ C ∧ 0 < γ ∧
    ∀ {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
      {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
      {φ : UnitTorusMollifier} {B A : ℝ} {m : Method q.setup}
      {s : Gauge W φ m B A} {w : Input} (h : s.Room w)
      {i l : ℕ} (hi : i ≤ l) (hl : l ≤ s.grid.k)
      {u t : ℝ} (hu : u ∈ s.grid.arc i) (ht : t ∈ s.grid.arc l),
      Alarm.Thermal.Slender t →
      ∀ {x : UnitTorus} {z : ℕ → Ω}, Board.Rest h i l x (A^2*Real.exp t) z →
      let a := h.contact hl ht
      let b := h.contact (hi.trans hl) hu
      b.S ≤ a.S →
      ‖returned a b z (markedSource a x) - cooled a b x z‖ ≤
        C*A/b.S^2*Real.exp (-(γ*A^2)) := by
  have hc : 0 ≤ heatCost := by unfold heatCost; positivity
  obtain ⟨C,γ,hC,hγ,hf⟩ := Alarm.marked_shell q.beta hc
  let L := |q.setup.loss.K*q.setup.M|
  refine ⟨L*C,γ,by unfold L; positivity,hγ,?_⟩
  intro Ω _ P W φ B A m s w h i l hi hl u t hu ht hs x z hv a b hb
  let r := Real.exp t
  have hr : 0 < r := Real.exp_pos _
  have hy : a.S = r^2 := by change time (-t) = r^2;rw [time,neg_neg]
  have ht' : 0 < r^2/32 := by positivity
  let p := a.medium h.cube z rfl hy
  have h₁ : Decay.Prepared p.U r heatCost := h.prior_prepared hl ht hr hy z
  have hclose : ∃ v : UnitTorusDomain, Screen.Supported v (testing (A^2*r) x) ∧
      ‖a.G z (markedSource a x) - (v:H)‖ ≤ C*r⁻¹^2*Real.exp (-(γ*A^2)) := by
    rw [Shot.markedSource_eq a (hQ := h.cube) rfl hy (ht:=ht') (by rw [hy]) x]
    exact (hf hr hs.1 hs.2 ht' rfl h.cube p h₁ x).2.2 (A^2) (sq_nonneg _)
  obtain ⟨g,hg,hg'⟩ := hclose
  have he := hv.response (f:=a.G z (markedSource a x)) hi hg
  rw [h.potential,h.potential] at he
  rw [returned_cooled,sub_right_comm,sub_self,zero_sub,norm_neg]
  have ha := s.pos
  have hL : 0 ≤ L := abs_nonneg _
  have hn := b.positive
  have hd : Shot.price s i l ≤ L*A/b.S := patch_price h (hi.trans hl) hu hl
  refine he.trans ((mul_le_mul hd hg' (norm_nonneg _) (by positivity)).trans ?_)
  have hh : C*r⁻¹^2 ≤ C/b.S := by
    rw [inv_pow,←div_eq_mul_inv]
    exact div_le_div_of_nonneg_left hC.le hn (hb.trans_eq hy)
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hh
    (Real.exp_pos _).le) (show 0 ≤ L*A/b.S by positivity)).trans_eq ?_
  ring

end Room
end Gauge
end Critical.Shield.Method.Vary
