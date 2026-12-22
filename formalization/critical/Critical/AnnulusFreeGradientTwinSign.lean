import Critical.SpatialFourthRitz
import Critical.AnnulusFreeGradientTwinGain
noncomputable section

namespace Critical.Shield.Alarm
open FixedMass PAM4D MeasureTheory ProbabilityTheory Modes Seed Filter Readout
open scoped ENNReal FixedMass InnerProductSpace Topology
local instance annulusTwinSignFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 480000
variable {a : RealAxis.HeatSymbol} {s δ ε : ℝ} {S : Set UnitTorus}
  {A : Hamiltonian} {f : UnitTorusL2}

theorem Stage.reading_error (p : Stage a A s δ) (hd : 0 < δ) (he : 0 ≤ ε)
    (h : Local.Ritz a A s ε S Set.univ f) :
    |Local.reading a A s S f - (⟪f,p.R f⟫_ℂ).re/s| ≤ ε := by
  have hh : Local.reading a A s Set.univ f = (⟪f,p.R f⟫_ℂ).re/s := by
    rw [Local.reading,Local.global_trial (v:=⟨p.R f,p.eqn.inDomain f⟩) p.pos hd p.lower p.symm
      (p.eqn.apply_inverse f),p.attained]
  have hl := h.compare p.pos hd he p.lower
  have hu : Local.reading a A s S f ≤ Local.reading a A s Set.univ f := by
    apply div_le_div_of_nonneg_right _ p.pos.le
    apply csSup_le ⟨0,Local.zero a A s S f⟩
    rintro _ ⟨u,_,rfl⟩
    exact Local.test (u:=u) Set.univ f p.pos hd p.lower (.of_forall fun _ h' => (h' trivial).elim)
  rw [← hh]
  exact abs_le.mpr ⟨by linarith only [hl],by linarith only [hu,he]⟩

end Critical.Shield.Alarm

namespace Critical.Shield.Frozen
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body RealAxis
open Method Method.Vary Method.Vary.Gauge Method.Vary.Gauge.Shot
open scoped FixedMass NNReal InnerProductSpace
local instance annulusTwinSlopeFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


theorem signed_direction {S : Set UnitTorus} {ε r : ℝ} (he : 0 ≤ ε)
    (hr : 0 < r) (hr' : r ≤ 1) (hl : ε*t₀ < r^2)
    (hc : Local.Ritz a (h.frozenLayer j z) (t₀) ε S Set.univ f) :
    |slope h a j z 0 D S f - (-(⟪D (green h hj z ha f),green h hj z ha f⟫_ℂ).re/(t₀))| ≤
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
  exact hm.trans_eq (by rw [div_eq_iff ht.ne']; ring)

end Reference
end Critical.Shield.Frozen
