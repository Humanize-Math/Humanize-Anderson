import Critical.MeterSensorMargin
import Critical.ScoreFinite
import Critical.ScoreUniform
import Critical.StripSound
import Critical.AlarmPriorRecords

/-! Selection is uniform over all later choices of the mass range and
the bootstrap constants. Only the length threshold may depend on them. -/
noncomputable section
namespace Critical.Shield.Alarm.Selection
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Method Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 520000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
open Method.Vary
variable {L T α : ℝ} {rates : Contact.Rates} {e : TailRange}
  {v : Visit (law P : Measure (Space Ω)) (CourseRange W φ m L B)}

def row (v : Visit (law P : Measure (Space Ω)) (CourseRange W φ m L B)) :
    Row W φ q (L+1) B := ⟨m,_,v,v.allowed⟩

theorem geometry :
    ∀ᶠ N in atTop, ∀ v : Visit (law P : Measure (Space Ω)) (CourseRange W φ m L B),
    N ≤ v.p.i.length → WideRecord W φ m L B J v.p → (row v).Geometry m.width.B := by
  filter_upwards [eventually_ge_atTop (m.width.B / m.C + 1)] with N hN v hn hv
  obtain ⟨G,hG,hg,ha,_⟩ := hv.matrix
  refine ⟨fun _ => ⟨G,hG,hg,ha⟩,le_rfl,?_⟩
  intro z
  have hc : m.width.B ≤ m.C * (⌊v.p.i.length⌋₊:ℝ) := by
    rw [mul_comm m.C,←div_le_iff₀ m.size]
    linarith only [hN,hn,Nat.lt_floor_add_one v.p.i.length]
  exact mul_le_mul_of_nonneg_right hc (Real.sqrt_nonneg _)

def Screens (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (L B T : ℝ) : Prop :=
  ∀ (J : ℝ) (rates : Contact.Rates) (e : TailRange), PeelControl W φ q m L B J rates e →
    ∀ᶠ N in atTop, ∀ v : Visit (law P : Measure (Space Ω)) (CourseRange W φ m L B),
      N ≤ v.p.i.length → ObservedRecord W φ q m L B J rates v.p v.j →
        (supply P).real ((row v).failures (Shield.Frozen.margin m.H)) ≤ Real.exp (-(T*v.p.i.length))

theorem screens (m : Method q.setup) (hc : 0 ≤ m.width.B)
    (d : Direct.List) (hK : 1 ≤ K) (hδ : K*(8*(10*q.setup.δ)*(2*Shield.Frozen.margin m.H+1)) < 1)
    (ha : 0 < α) (l : Direct.List) (E : ℕ → ℕ → ℝ)
    (small : ∀ i, Tendsto (E i) atTop (𝓝 0))
    (h : ∀ n : ℕ,
      let a := method hc d n m
      ∀ (J : ℝ) (rates : Contact.Rates) (e : TailRange), PeelControl W φ q a L B J rates e →
        ∀ᶠ N in atTop, ∀ v : Visit (law P : Measure (Space Ω)) (CourseRange W φ a L B),
        N ≤ v.p.i.length → ObservedRecord W φ q a L B J rates v.p v.j →
        (row v).Paid ha K T l E n (1/((n:ℝ)+1))) :
    ∀ᶠ n in atTop, Screens W φ (method hc d n m) L B T := by
  let S (n : ℕ) (u : ℝ × Contact.Rates × TailRange) (r : Row W φ q (L+1) B) : Prop :=
    let a := method hc d n m
    PeelControl W φ q a L B u.1 u.2.1 u.2.2 ∧
      ∃ v : Visit (law P : Measure (Space Ω)) (CourseRange W φ a L B),
        ObservedRecord W φ q a L B u.1 u.2.1 v.p v.j ∧ r = row v
  have hh (n : ℕ) (u : ℝ × Contact.Rates × TailRange) :
      ∀ᶠ N in atTop, ∀ r, S n u r → N ≤ r.len →
        r.Geometry m.width.B ∧ r.m.probes = (bank hc d n).tests ∧
        r.Paid ha K T l E n (1/((n:ℝ)+1)) := by
    by_cases hp : PeelControl W φ q (method hc d n m) L B u.1 u.2.1 u.2.2
    · filter_upwards [geometry (m := method hc d n m) (W := W) (φ := φ) (L := L)
        (B := B) (J := u.1), h n _ _ _ hp] with N hN h r hr hn
      obtain ⟨_,v,hv,rfl⟩ := hr
      exact ⟨hN v hn hv.1.wide,rfl,h v hn hv⟩
    exact .of_forall fun _ _ hs => (hp hs.1).elim
  filter_upwards [Row.finite hc d S hK (Shield.Frozen.margin_pos m.pos).le hδ ha l E small hh] with n hn
  intro J rates e hp
  filter_upwards [hn (J,rates,e)] with N hN v hv he
  exact hN (row v) ⟨hp,v,he,rfl⟩ hv

end Critical.Shield.Alarm.Selection
