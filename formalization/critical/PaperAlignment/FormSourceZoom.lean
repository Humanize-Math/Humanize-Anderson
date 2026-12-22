import PaperAlignment.FormSourceMatch

/-! Physical inverses on both sides, in observation units. At d = 0
the incoming time is the observation. The outgoing time indexed by d
coincides with the incoming time indexed by d+1, eventually. -/
noncomputable section
namespace Critical.Shield.Alarm.OffBall
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method
open scoped FixedMass Topology
local instance inputZoomFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 92000

variable {β κ : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup}
  {scope : Course (Space Ω) m → Prop} {v : Visit (supply P) scope}
  {A : Set (Space Ω)}


local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))


variable {L B : ℝ} {E : Set (ℕ → Ω)}



variable {u z : Space Ω}

def scaledInverse (v : Visit (supply P) scope) (z : Space Ω) (d : ℕ) (t : ℝ) : RealOp :=
  let w := v.site.window z
  let R := Readout.resolved (Local.op v.p.a ((v.p.pre (v.j-d)).A z) t)
  w.view ∘L ((R.restrictScalars ℝ) ∘L (w.t⁻¹ • w.view.adjoint))

def incomingInverse (v : Visit (supply P) scope) (z : Space Ω) (d : ℕ) :=
  scaledInverse v z d (v.stamp d)

def outgoingInverse (v : Visit (supply P) scope) (z : Space Ω) (d : ℕ) :=
  scaledInverse v z d (v.p.r.t (v.j-d))

theorem SameObservation.scaled (h : SameObservation v u z) (d : ℕ) (t : ℝ) :
    scaledInverse v u d t = scaledInverse v z d t := by
  simp only [scaledInverse,h.window,(h.prior _ (Nat.sub_le _ d)).1]

theorem SameObservation.incoming (h : SameObservation v u z) (d : ℕ) :
    incomingInverse v u d = incomingInverse v z d := h.scaled d _

theorem SameObservation.outgoing (h : SameObservation v u z) (d : ℕ) :
    outgoingInverse v u d = outgoingInverse v z d := h.scaled d _

theorem scaled_resolved (d : ℕ) (b : Earlier (v.site.window z) (10*q.setup.δ))
    (h : b.A = (v.p.pre (v.j-d)).A z) :
    scaledInverse v z d b.s = b.zoom := by
  have he : ∃ S, IsDomainInverse (Local.op v.p.a b.A b.s) S :=
    ⟨b.stage.R,b.stage.eqn⟩
  have hh : Readout.resolved (Local.op v.p.a b.A b.s) = b.stage.R := by
    rw [Readout.resolved,dif_pos he,he.choose_spec.unique b.stage.eqn]
  unfold scaledInverse
  simp only [← h,hh]
  rfl

theorem incoming_eq (x : Alarm.Track v z) (d : ℕ) :
    incomingInverse v z d = (x.level d).zoom := by
  unfold incomingInverse
  rw [← x.stamp d]
  exact scaled_resolved d (x.level d) (x.level_hamiltonian d)

theorem outgoing_eq (x : Alarm.Track v z) (hr : Regular v.p) (d : ℕ) :
    outgoingInverse v z d = (x.after hr d).zoom := by
  exact scaled_resolved d (x.after hr d) rfl

end Critical.Shield.Alarm.OffBall
