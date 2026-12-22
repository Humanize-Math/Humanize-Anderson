import Critical.StripLocalLoose
import Critical.RollingGate

/-! The concrete weak bounds on a single physical arc. The first
time may have an incoming mesh different from the one used on the
open part of the arc. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
open Trajectory (StripChain Rules)
variable {L M R A u c y t : ℝ} {a : Course (Space Ω) m}
  {p : StripChain State (-L) (-N)} {x z : State} {i j : ℕ}
  {s : Gauge W φ m B L} {v : Gauge W φ m B M}
  {r : Rules} {rates : Contact.Rates}

variable {a₀ a₁ : ℝ} {f : ℝ → State}

def Zone (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B J R y M : ℝ) (x : State) : Prop :=
  Loose β (J/2) M x ∧ ∃ v : Gauge W φ m B M, Through (v.sample x) P y R

structure ArcData (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B J R y a₀ a₁ : ℝ) (f : ℝ → State) : Prop where
  cont : ContinuousOn f (Icc a₀ a₁)
  slot : ∃ n, Trajectory.Slot n a₀ a₁
  length : y ≤ -β*(-a₀)
  gauges : ∀ M ≥ -a₁, Nonempty (Gauge W φ m B M)
  radius : 0 < R
  mass : 0 < J

namespace ArcData
variable (d : ArcData W φ m B J R y a₀ a₁ f)

include d

theorem upper (ht : t ∈ Icc a₀ a₁) : -t ≤ (⌊-a₁⌋₊:ℝ)+1 := by
  obtain ⟨n,h⟩ := d.slot
  have hn : n ≤ ⌊-a₁⌋₊ := Nat.le_floor (by linarith only [h.strip.2])
  linarith only [h.strip.1,ht.1,(show (n:ℝ) ≤ ⌊-a₁⌋₊ by exact_mod_cast hn)]

theorem floor_eq (ht : t ∈ Ioc a₀ a₁) : ⌊-t⌋₊ = ⌊-a₁⌋₊ := by
  apply le_antisymm _ (Nat.floor_mono (neg_le_neg ht.2))
  have hi := d.upper (left_mem_Icc.mpr (ht.1.le.trans ht.2))
  have hp := (d.gauges _ le_rfl).some.pos.trans_le (neg_le_neg ht.2)
  have he := Nat.floor_le hp.le
  by_contra! h
  have hh : (⌊-a₁⌋₊:ℝ)+1 ≤ ⌊-t⌋₊ := by exact_mod_cast (show ⌊-a₁⌋₊+1 ≤ ⌊-t⌋₊ from h)
  linarith only [ht.1,hi,he,hh]

theorem after (g : Gauge W φ m B (-a₁)) (ht : t ∈ Ioc a₀ a₁) :
    Zone W φ m B J R y (-t) (f t) ↔
      Loose β (J/2) (-t) (f t) ∧ Through (g.rolling (-t) (f t)) P y R := by
  have hn := neg_le_neg ht.2
  have hy := d.length.trans_lt (mul_lt_mul_of_neg_left (neg_lt_neg ht.1)
    (neg_neg_of_pos q.beta))
  have he (v : Gauge W φ m B (-t)) := g.through (R := R) v (f t) hn (d.floor_eq ht) hy
  exact and_congr_right fun _ => ⟨by
    rintro ⟨v,hv⟩
    exact (he v).mpr hv,fun h => ⟨(d.gauges _ hn).some,(he _).mp h⟩⟩

theorem closed (ha : Zone W φ m B J R y (-a₀) (f a₀)) :
    IsClosed {t ∈ Icc a₀ a₁ | Zone W φ m B J R y (-t) (f t)} := by
  let g := (d.gauges _ le_rfl).some
  let D := {t ∈ Icc a₀ a₁ | Loose β (J/2) (-t) (f t)}
  have hs : D ⊆ Icc a₀ a₁ := fun _ h => h.1
  have hd : IsClosed D := loose_closed β (J/2) isClosed_Icc d.cont
    (fun _ ht => g.pos.trans_le (neg_le_neg ht.2))
  have hh := g.rolling_closed (M := fun t => -t) (y := y) continuousOn_id.neg (d.cont.mono hs)
    (fun _ ht => neg_le_neg ht.1.2) (fun _ ht => d.upper ht.1)
    (fun _ ht => ht.2.safe d.mass) d.radius hd
  have hl := d.slot.choose_spec.order
  convert (show IsClosed ({a₀} : Set ℝ) from isClosed_singleton).union hh using 1
  ext t
  constructor
  · intro ht
    rcases ht.1.1.eq_or_lt with h|h
    · exact Or.inl h.symm
    obtain ⟨h₁,h₂⟩ := (d.after g ⟨h,ht.1.2⟩).mp ht.2
    exact Or.inr ⟨⟨ht.1,h₁⟩,h₂⟩
  intro ht
  rcases ht with h|⟨⟨ht,hl'⟩,hu⟩
  · have h' : t = a₀ := h
    subst t
    exact ⟨left_mem_Icc.mpr hl,ha⟩
  refine ⟨ht,?_⟩
  rcases ht.1.eq_or_lt with h|h
  · rwa [← h]
  exact (d.after g ⟨h,ht.2⟩).mpr ⟨hl',hu⟩

end ArcData
end Critical.Shield.Method.Vary
