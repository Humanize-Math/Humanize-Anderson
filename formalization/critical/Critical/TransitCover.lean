import Critical.AlarmOneInput

noncomputable section
namespace Critical.Shield.Method.Half
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Shield Shield.Method Shield.Alarm Topology
open scoped FixedMass NNReal ContinuousMap InnerProductSpace
local instance transitCoverInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000

variable {β N M τ : ℝ} {q : Seed.Plan β} {m : Method q.setup}
  {r : Mesh q.setup N τ} {s : Mesh q.half.setup M τ}
  {i j : ℕ} {n : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {L B J A : ℝ}
  {rates : Contact.Rates} {e : TailRange}
  {ρ : Cutoff} {G : KineticMatrix} {hG : matrixCube G (1/8)} {c x : ℝ}
  {r₁ : Mesh q.setup N (micro L B ρ)} {s₁ : Mesh q.half.setup M (micro L B ρ)}
  {hn : 0 < (⌊ρ.length⌋₊:ℝ)}



variable {R : ℝ}

theorem One.include_earlier {T : ℝ} (hr : 0 < R)
    (hd : β ≤ 10*q.δ) (p : Record.Point M L) (x : ℝ) (hM : M ≤ 2*N)
    (hp : Principal p.kinetic)
    (hs : Start φ (Seed.copy W 0) q.half.setup (L+1) B M p.i)
    (hf : Fits q.half.setup M ⌊p.i.length⌋₊ m.half.width.B)
    (h : One W φ m R (L+1) B N p.i p.c x (matrixCube_of_upper p.symm p.cube))
    (hT : N ≤ T) :
    Trajectory.Chart.RunsIn W φ (BeforeCap (m := m) P (4*R)) (L+1) B T p.i p.c x
      (matrixCube_of_upper p.symm p.cube) := by
  obtain ⟨hn,r,ha⟩ := h
  let a := Alarm.physical W φ m (L+1) B N p.i p.c x (matrixCube_of_upper p.symm p.cube) hn r
  obtain ⟨s⟩ := hs.grid_exists
  let ξ := x
  let a' := Alarm.physical W φ m.half (L+1) B M p.i p.c ξ
    (matrixCube_of_upper p.symm p.cube) hn s
  have hd' : β/2 ≤ 10*q.half.δ := by
    change β/2 ≤ 10*q.δ
    linarith only [hd,q.beta]
  have hc : ∀ i ≤ s.k, ContinuousOn (heightAt a' P i) (s.arc i) := by
    intro i hi
    apply (m.half.track_continuous W φ q.half p s hs hf hp hd' i hi).congr
    intro t he
    exact (m.half.track_supply W φ q.half p s hs hf hp hd' ξ hi he).symm
  have hb := ha.below hr (continuous (r₁ := r) hM hc)
  intro hn' s' i hi _ t ht
  have hu := mul_le_mul_of_nonneg_left hT (by norm_num : (0:ℝ) ≤ 2)
  change i < s'.k at hi
  rw [height (s₁ := twice r) (m := m) (W := W) (φ := φ) (hG := matrixCube_of_upper p.symm p.cube)
    (hn := hn') (r₁ := s') (x := x) (c := p.c) hu hi t]
  rw [← same_height (m := m) (W := W) (φ := φ) (hG := matrixCube_of_upper p.symm p.cube)
    (hn := hn) (r₁ := r) (x := x) (c := p.c) i t]
  exact hb i (common s' (twice r) hu hi).1 t (included s' (twice r) hu hi ht)

end Critical.Shield.Method.Half
