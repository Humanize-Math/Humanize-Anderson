import Critical.AlarmTiltArc
import Critical.AlarmOneSamples

/-! The shorter schedule needs only full-length, half-exponent bounds
at the original mass. The strict cap for the displaced mass will follow
from the comparison and is not required as an input. -/
noncomputable section
namespace Critical.Shield.Method.Tilt
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Shield Shield.Method Shield.Alarm Topology
open scoped FixedMass NNReal ContinuousMap InnerProductSpace
local instance alarmTiltPrefixInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000

variable {β N M τ : ℝ} {q : Seed.Plan β} {m : Method q.setup}
  {r : Mesh q.setup N τ}
  {i j : ℕ} {n : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {L B J A : ℝ}
  {rates : Contact.Rates} {e : TailRange}
  {ρ : Cutoff} {G : KineticMatrix} {hG : matrixCube G (1/8)} {c x : ℝ}
  {r₁ : Mesh q.setup N (micro L B ρ)}
  {hn : 0 < (⌊ρ.length⌋₊:ℝ)}



def course (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (p : Record.Point M L) (r : Mesh q.setup N (micro (L+1) B p.i))
    (h : Start φ (Seed.copy W 0) q.setup (L+1) B N p.i) (d : ℝ) :=
  physical W φ m (L+1) B N p.i d (p.i.y*Real.sqrt p.G.det/p.i.length - 1)
    (matrixCube_of_upper p.symm p.cube) h.good.2.1.1 r

variable {H : ℝ}

structure Data (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (L B J A : ℝ) (rates : Contact.Rates)
    (e : TailRange) (H : ℝ) : Prop where
  close : β ≤ 10*q.δ
  seeds : Trajectory.Chart.SeedRange φ (Seed.copy W 0) (β/2) L B
  high : A ≤ rates.height φ (β/2) J
  peel : PeelControl W φ q.half m.half L B J rates e
  bounds : SurveyBounds W φ m (L+1) B (Half.Domain W φ m L B J A) H

variable [StandardBorelSpace Ω] [Nonempty Ω]

theorem Data.prefix (y : Data W φ m L B J A rates e H) :
    ∀ᶠ M in atTop, ∀ {N : ℝ} (p : Record.Point M L) (r : Mesh q.setup N (micro (L+1) B p.i))
      (h : Start φ (Seed.copy W 0) q.setup (L+1) B N p.i),
    Fits q.setup N ⌊p.i.length⌋₊ m.width.B → Principal p.kinetic →
    Half.Domain W φ m L B J A (course W φ m p r h p.c) →
    ∀ d : ℝ, |d| ≤ L*Real.exp (2*M) → |p.c-d| ≤ Real.sqrt (β/2) →
    ∀ j < r.k, ∀ u ∈ r.arc j,
    |heightAt (course W φ m p r h d) P j u - heightAt (course W φ m p r h p.c) P j u| ≤
      Real.exp (-(β/4)*M) := by
  obtain ⟨T,ht⟩ := y.seeds q.half
  obtain ⟨D,hd⟩ := y.bounds.trust
  obtain ⟨g⟩ := y.bounds.family
  have hpeel := Half.range y.peel y.seeds y.close y.high
  have hd' : β/2 ≤ 10*q.half.δ := by
    change β/2 ≤ 10*q.δ
    linarith only [y.close,q.beta]
  filter_upwards [eventually_ge_atTop T,eventually_ge_atTop D,
    Shield.fits q.half.setup m.half.width.B, hpeel.estimates 1 zero_lt_one,
    arc W φ m.half L B rates g.half.moving hd'] with M hn hu hf he ha
  intro N p r h _ hp hs d hm hc j hj u hy
  have hlen := p.size.length
  have ht' := ht M hn p.i hlen.ge (by linarith only [hlen,p.i.length_pos]) p.size.strength
  obtain ⟨s⟩ := ht'.1.grid_exists
  have hM : M ≤ 2*N := hlen.ge.trans h.high
  let ξ := p.i.y*Real.sqrt p.G.det/p.i.length - 1
  let a := course W φ m p r h p.c
  let b := physical W φ m.half (L+1) B M p.i p.c ξ (matrixCube_of_upper p.symm p.cube)
    h.good.2.1.1 s
  have hprior : priorSafe a P j := fun l hl => hd a hs (hu.trans hlen.ge) l (hl.trans hj)
  have ho : LowOrders a P j u p.g rates := (he a hlen hs j hj hprior u hy).1
  have heq : courseField a j u = courseField b j u :=
    Half.field (W := W) (φ := φ) (m := m) (x := ξ) (hG := matrixCube_of_upper p.symm p.cube)
      (c := p.c) (hn := h.good.2.1.1) (r₁ := r) (s₁ := s) hM hj u
  have ho' : LowOrders b P j u p.g rates :=
    ⟨by rw [← heq]; exact ho.first,by rw [← heq]; exact ho.pair⟩
  have hv := ha p s ht' (hf _ hlen.ge) hp d hm hc ξ j (Half.common r s hM hj).1
    u (Half.included r s hM hj hy) ho'
  have ht₀ (z : ℝ) : heightAt (course W φ m p r h z) P j u =
      heightAt (physical W φ m.half (L+1) B M p.i z ξ (matrixCube_of_upper p.symm p.cube)
        h.good.2.1.1 s) P j u :=
    Half.height (W := W) (φ := φ) (m := m) (x := ξ) (hG := matrixCube_of_upper p.symm p.cube)
      (c := z) (hn := h.good.2.1.1) (r₁ := r) (s₁ := s) hM hj u
  rw [ht₀,ht₀,show β/4 = β/2/2 by ring]
  exact hv

end Critical.Shield.Method.Tilt

