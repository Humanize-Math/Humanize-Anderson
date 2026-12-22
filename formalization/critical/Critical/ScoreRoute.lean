import Critical.ScoreVisits
import Critical.AlarmHalfState

/-! A probe table can be changed outside the radii of a given mesh
without altering any of the physical states or prior tests inside it. -/
noncomputable section
namespace Critical.Shield.Alarm.Selection
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Method Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 180000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
open Method.Vary
variable {L T α : ℝ} {rates : Contact.Rates} {e : TailRange}

variable {f g : ℝ → Probes} {ρ : Cutoff} {x c n τ : ℝ}
  {a : RealAxis.HeatSymbol} {r : Mesh q.setup N τ}
  {G : KineticMatrix} {hG : matrixCube G (1/8)} {hn : 0 < (⌊ρ.length⌋₊:ℝ)}
  {s : Mesh q.setup N (micro L B ρ)}
  {j : ℕ}


def route (m : Method q.setup) (f : ℝ → Probes) : Method q.setup := {m with probes := f}

def Matched (r : Mesh q.setup N τ) (f g : ℝ → Probes) :=
  ∀ j < r.k, f (Real.sqrt (r.t (j+1))) = g (Real.sqrt (r.t (j+1)))

namespace Matched
open scoped ContinuousMap
variable (W m a) (hn' : 0 < n) (u : Sample (Space Ω))

private theorem update_eq (p q : Rule (Space Ω)) (h : p.m j u = q.m j u) :
    p.update r hn' j u = q.update r hn' j u := by
  let mk (w : Rule (Space Ω)) : Paint (Space Ω) :=
    ⟨fun _ => w.m j u,fun _ => w.meas j u,fun _ => w.range j u⟩
  have he : mk p = mk q := by
    unfold mk
    congr 1
    exact funext fun _ => h
  exact congrArg (fun w : Paint (Space Ω) => ((w.flow r hn').atStep j u).sample (fun _ => true)) he

private theorem state_eq (p l : Rule (Space Ω))
    (h : ∀ i < r.k, ∀ v, p.m i v = l.m i v) (hj : j ≤ r.k) :
    p.state r hn' u j = l.state r hn' u j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rewrite [Rule.state,Rule.state,ih (Nat.le_of_succ_le hj)]
    exact update_eq (r := r) (j := j) hn' (l.state r hn' u j) p l (h _ hj _)

theorem state (h : Matched r f g) (hj : j ≤ r.k) :
    ((route m f).rule W r a n).state r hn' u j =
      ((route m g).rule W r a n).state r hn' u j := by
  refine state_eq (r := r) hn' u _ _ ?_ hj
  intro i hi v
  let F (d : Probes) := (Frozen.guarded d v a (sensorRef q.setup a) (r.pos (i+1))
    (m.width.B*Real.sqrt (r.t (i+1))) (m.C*n*Real.sqrt (r.t (i+1))) m.H (10*q.setup.δ)).mask
      m.d (Real.sqrt_pos.mpr (r.pos (i+1))) (m.input W r n i)
  exact congrArg F (h i hi)

variable (φ hG hn s c x)
local notation "leftCourse" => physical W φ (route m f) L B N ρ c x hG hn s
local notation "rightCourse" => physical W φ (route m g) L B N ρ c x hG hn s

theorem pre (h : Matched s f g) (hj : j ≤ s.k) :
    (leftCourse).pre j = (rightCourse).pre j := by
  let d := sample φ (Seed.copy W 0) B ρ c (matrixKinetic G hG)
  let a := matrixHeat G hG
  let p := (route m f).rule W s a ⌊ρ.length⌋₊
  let q := (route m g).rule W s a ⌊ρ.length⌋₊
  change (p.flow s hn d).before d j = (q.flow s hn d).before d j
  exact (p.before s hn d j).trans ((state (W := W) (m := m) (a := a)
    (hn' := hn) (u := d) h hj).trans (q.before s hn d j).symm)

theorem trusted (h : Matched s f g) (hj : j < s.k) :
    (leftCourse).trusted (supply P) j = (rightCourse).trusted (supply P) j := by
  let F (d : Probes) (v : Sample (Space Ω)) := ∀ i : Fin (s.tiles j).n,
    (supply P).real {ω | ∃ y, dist y ((s.tiles j).center i) ≤ 2*Real.sqrt (s.t (j+1)) ∧
      (m.H-2 ≤ d.run v (matrixHeat G hG) (s.t (j+1)) (m.C*⌊ρ.length⌋₊*Real.sqrt (s.t (j+1))) ω y ∨
      Screen.rayleigh (matrixHeat G hG) (Screen.form (v.A ω)) (s.t (j+1))
        (testing (m.width.B*Real.sqrt (s.t (j+1))) y) ≤ 7*(10*q.setup.δ))} ≤
      deviation ρ x (micro L B ρ) (s.t (j+1))
  change F (f (Real.sqrt (s.t (j+1)))) ((leftCourse).pre j) =
    F (g (Real.sqrt (s.t (j+1)))) ((rightCourse).pre j)
  exact congrArg₂ F (h j hj) (h.pre (W := W) (m := m) (φ := φ) (hG := hG) (hn := hn) (s := s) (c := c) (x := x) hj.le)

theorem height (h : Matched s f g) (hj : j ≤ s.k) (t : ℝ) :
    heightAt (leftCourse) P j t = heightAt (rightCourse) P j t := by
  let F (v : Sample (Space Ω)) :=
    radiusTime t * ∫ z, Alarm.Kernel.constant (arcPotential (matrixHeat G hG) v t) z ∂supply P
  exact congrArg F (h.pre (W := W) (m := m) (φ := φ) (hG := hG) (hn := hn) (s := s) (c := c) (x := x) hj)

end Matched
end Critical.Shield.Alarm.Selection

