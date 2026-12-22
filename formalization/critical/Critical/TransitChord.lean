import Critical.TransitFitted
import Critical.TransitPair

/-! A comparison of means at the two ends of a physical segment.
The strict clock test at the original cutoff follows from the
cutoff filter. The other test is needed only for a dyadic record. -/

noncomputable section
namespace Critical.Trajectory.Chart
open PAM4D FixedMass MeasureTheory Modes Readout Shield Shield.Method Filter Set
open scoped FixedMass InnerProductSpace Interval Topology
local instance transitChordInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 560000
set_option synthInstance.maxHeartbeats 95000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (q : Chart) (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (d : LocalPlan (q.rate/2)) (B : ℝ) (s : Seed.Plan d.s.β) (m : Method s.setup)

open Alarm Alarm.Selection
variable {J A ρ : ℝ} {f : ℕ}


def HeldMeans {N : ℝ} (r : Record.Point N q.L) (x : ℝ) (l : ℕ)
    (p z : Record.Box) (S : ℝ) : Prop :=
  let F := q.physicalMean φ W d B s m (q.radialChoice d B s) l r.i r.G
  let ε := Real.exp (-(8*(2*q.massRate))*S)
  |q.localMean φ W d B s m l p - F x| ≤ ε ∧
  |q.localMean φ W d B s m l z - F r.c| ≤ ε

def Chord (J A : ℝ) (i : Cutoff) (x : ℝ) (j : ℕ) : Prop :=
  let p := q.record i (q.plan i).base
  let z := q.record i x
  let r := q.point (j+1) (z (j+1))
  let y := q.trackMass (q.align φ W d B s m) i x (j+1)
  q.FitPair φ W d B s m J A j (p (j+1)) (z (j+1)) ∧
  (q.physicalMean φ W d B s m (q.radialChoice d B s) (j+1) r.i r.G y =
    q.localMean φ W d B s m (j+1) (p (j+1)) →
    q.HeldMeans φ W d B s m r y j (p j) (z j) (scale j)) ∧
  (j+1 = i.last → ∀ (hi : Record.Corridor i.length i)
      (hx : |x| ≤ q.L*Real.exp (2*i.length)),
    q.HeldMeans φ W d B s m (q.terminalPoint i x hi hx) (q.plan i).base (j+1)
      (p (j+1)) (z (j+1)) (scale j))

def LastSegment (J A : ℝ) (i : Cutoff) (x : ℝ) : Prop :=
  ∀ (hi : Record.Corridor i.length i) (hx : |x| ≤ q.L*Real.exp (2*i.length)),
    q.SafeMasses φ W d B s m J A (q.terminalPoint i x hi hx) i.last (uIoo (q.plan i).base x)

theorem short_terminal {i : Cutoff} {x : ℝ}
    (hi : Record.Corridor i.length i) (hx : |x| ≤ q.L*Real.exp (2*i.length))
    (h : |i.y/i.length-1| ≤ 1/Real.sqrt i.length) :
    q.ShortClock (q.terminalPoint i x hi hx) := by
  constructor
  · intro l k
    change |(1 : KineticMatrix) l k - (1 : KineticMatrix) l k| ≤ 1/Real.sqrt i.length
    rw [sub_self,abs_zero]
    positivity
  simpa only [terminalPoint,Matrix.det_one,Real.sqrt_one,mul_one] using h

theorem check_chord (hB : 0 < B) (norms : Collar.normalized m) (u : ℝ)
    (hs : SeedRange φ (Seed.copy W 0) d.s.β q.L B)
    (bounds : SurveyBounds W φ m (q.L+1) B (Half.Domain W φ m q.L B J A) (|m.badRate|+12))
    (screens : Unbalanced.Screens W φ m q.L B (|m.badRate|+13))
    (hρ : 0 < q.η) (o : Half.Readings W φ m q.L B J A q.η f) (hρ' : q.η < 1/2) :
    ∀ᶠ j in atTop, ∀ᶠ i in Cutoff.approach u,
      |(q.plan i).base| ≤ q.L*Real.exp (2*i.length) → ∀ x : ℝ,
      q.LastSegment φ W d B s m J A i x → ∀ l, j ≤ l → l < i.last →
      q.ShortClock (q.point (l+1) (q.record i x (l+1))) →
      q.Chord φ W d B s m J A i x l →
      q.LinePair φ W d B s m (Half.Domain W φ m q.L B J A) (q.align φ W d B s m)
        i x l (f+1) f := by
  obtain ⟨j₀,h₀⟩ := eventually_atTop.mp
    ((q.check_pair φ W d B s m hB norms hs bounds screens hρ o hρ').and
      (q.check_segment φ W d B s m hs bounds screens hρ o))
  filter_upwards [eventually_ge_atTop j₀] with j hj
  filter_upwards [Seed.sqrt_defect (u := u)] with i hi
  intro hb x hx l hl hu hc hh
  obtain ⟨ha,hb'⟩ := h₀ l (hj.trans hl)
  obtain ⟨hf,he,ht⟩ := hh
  obtain ⟨hp,hy,hw⟩ := ha _ _ hc hf
  refine ⟨q.align_bound φ W d B s m _ _ _,⟨hp,he hy⟩,hw,?_⟩
  intro hk h₁ h₂
  have hd := dyadic_of_lt hu
  rw [← hk] at hd
  have hh' := hx h₁ h₂
  rw [← hk] at hh'
  exact ⟨hb' (l+1) (Nat.le_succ _) le_rfl _ hd.1 hd.2.le _ hb
    (q.short_terminal h₁ h₂ hi) hh',ht hk h₁ h₂⟩

end Critical.Trajectory.Chart
