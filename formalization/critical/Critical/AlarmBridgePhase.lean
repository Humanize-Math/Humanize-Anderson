import Critical.AlarmBridgeRaySlope
import Critical.MeterPhases

/-! Continuity estimates along a fixed recorded mesh pass to the
restored samples, including the endpoint after the last insertion. -/
noncomputable section

namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance alarmBridgePhaseInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 245000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body

open MeanPath
namespace Along
variable {L : ℝ} {i : Cutoff} {r : Mesh q.setup N (micro (L+1) B i)}
    {p v : Record.Point N L} {a b : Course (Space Ω) m} {j : ℕ}

def incoming (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (B : ℝ) (p : Record.Point N L) :=
  Seed.sample φ (Seed.copy W 0) B p.i p.c p.kinetic

def cube (p : Record.Point N L) := matrixCube_of_upper p.symm p.cube

theorem At.kinetic (h : At W φ m r p a) (j : ℕ) :
    (snapshot W a j).ref.D = (matrixKinetic p.G (cube p)).D := by
  change (a.pre j).ref.D = _
  rw [← h.phase h.floor j]
  exact congrArg Modes.Kinetic.D
    ((m.rule W r (Readout.reference p) ⌊i.length⌋₊).principal r h.floor (incoming W φ B p) j)

private theorem At.conditions (h : At W φ m r p a)
    (hn : 0 < (⌊i.length⌋₊:ℝ)) (z : ℕ → Ω) (k : ℕ) (hk : k < r.k) :
    let f := VaryMass.phase r hn (m.rule W r (matrixHeat p.G (cube p)) ⌊i.length⌋₊)
      (incoming W φ B p) k
    ‖f.V (restore W z)‖ ≤ q.setup.potential/micro (L+1) B i ∧
      Screen.Lower (matrixHeat p.G (cube p))
        (Screen.form (f.A (restore W z))) (r.t (k+1)) (10*q.setup.δ) := by
  intro f
  have he : f = a.pre k := h.phase hn k
  rw [he]
  exact ⟨h.bound hk.le z,h.gap hk _⟩

theorem phase_cost (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup)
    (r : Mesh q.setup N (micro (L+1) B i)) (hn : 0 < (⌊i.length⌋₊ : ℝ)) (hj : j ≤ r.k) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {p v : Record.Point N L} {a b : Course (Space Ω) m},
      At W φ m r p a → At W φ m r v b →
      ∀ (z : ℕ → Ω) {ε : ℝ}, 0 ≤ ε → (∀ k l, |p.G k l - v.G k l| ≤ ε) →
        ‖(incoming W φ B p).V (restore W z) - (incoming W φ B v).V (restore W z)‖ ≤ ε →
        ‖(snapshot W a j).V z - (snapshot W b j).V z‖ ≤ C*ε := by
  have ht : 0 < micro (L+1) B i := (r.pos 0).trans_eq r.start
  obtain ⟨C,hC,h⟩ := m.phase_change W r hn j (div_nonneg q.setup.bound ht.le)
  refine ⟨C,hC,?_⟩
  intro p v a b ha hb z ε he hG hd
  change ‖(a.pre j).V (restore W z) - (b.pre j).V (restore W z)‖ ≤ _
  rw [← ha.phase hn j,← hb.phase hn j]
  exact h (restore W z) (cube p) (cube v) (incoming W φ B p) (incoming W φ B v) rfl rfl
    (fun k hk => ha.conditions hn z k (hk.trans_le hj))
    (fun k hk => hb.conditions hn z k (hk.trans_le hj)) he hG hd

end Along
end Critical.Shield.Method.Vary

