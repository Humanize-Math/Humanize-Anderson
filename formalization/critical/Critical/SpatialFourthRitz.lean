import Critical.TransitFixedCompression
import Critical.SpatialFourthSeed

noncomputable section
namespace Critical.Shield.Frozen
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body RealAxis
open Method Method.Vary Method.Vary.Gauge Method.Vary.Gauge.Shot
open scoped FixedMass NNReal InnerProductSpace
local instance spatialFourthRitzInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 670000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
namespace Reference
variable {A : ℝ} {s : Gauge W φ m B A} {w : Input} {j : ℕ} (h : s.Room w)
    (hj : j < s.grid.k) (z : ℕ → Ω) {a : HeatSymbol} (ha : Above h.symbol a)
    (v : Input) (D : UnitTorusOperator) (f : UnitTorusL2)

local notation "t₀" => s.grid.t (j+1)
local notation "δ₀" => 10*q.setup.δ
local notation "c₀" => h.frozenFace hj

open Method.MeanPath


theorem kinetic_empty (f : UnitTorusDomain) : kineticJet (0:State) f = 0 := by
  have hh := kineticJet_bound (0:State) f
  have hv : Trajectory.Body.kinetic (0:State) = 0 := rfl
  rw [hv,norm_zero,mul_zero,zero_mul] at hh
  exact norm_le_zero_iff.mp hh

theorem frozen_bounded_direction {S : Set UnitTorus} {ε r : ℝ} (he : 0 ≤ ε)
    (hr : 0 < r) (hr' : r ≤ 1) (hl : ε*t₀ < r^2)
    (hc : Local.Ritz a (h.frozenLayer j z) (t₀) ε S Set.univ f) :
    |slope h a j z 0 D S f| ≤
      ‖⟪D (green h hj z ha f), green h hj z ha f⟫_ℂ‖/(t₀) +
        ‖D‖*(2+4*(‖f‖^2 * t₀/(δ₀) + 1))*r/(δ₀) := by
  have hm := compression h hj z ha 0 D f he hr hr' hl hc
  have hp : formPrice (t₀) (δ₀) (q.setup.potential/s.startTime) 0 D =
      ‖D‖*((t₀)/(δ₀)) := by
    have hv : kinetic (0:Input).2.1 = 0 := rfl
    simp [formPrice,hv]
  have ht := s.grid.pos (j+1)
  have heq : Screen.form (insertion 0 D) (vector h hj z ha f) =
      (⟪D (green h hj z ha f),green h hj z ha f⟫_ℂ).re := by
    change (⟪kineticJet (0:State) _ + D _,_⟫_ℂ).re = _
    rw [kinetic_empty,zero_add]
    rfl
  rw [← full h hj z ha 0 D f,heq,hp] at hm
  let c := -(⟪D (green h hj z ha f),green h hj z ha f⟫_ℂ).re/(t₀)
  have hh : |c| ≤ ‖⟪D (green h hj z ha f),green h hj z ha f⟫_ℂ‖/(t₀) := by
    rw [show |c| = _ from abs_div _ _,abs_neg,abs_of_pos ht]
    exact div_le_div_of_nonneg_right (Complex.abs_re_le_norm _) ht.le
  calc
    _ = |c + (slope h a j z 0 D S f - c)| := by rw [add_sub_cancel]
    _ ≤ _ := (abs_add_le _ _).trans ((add_le_add hh hm).trans_eq (by congr 1; rw [div_eq_iff ht.ne']; ring))

end Reference
end Critical.Shield.Frozen
