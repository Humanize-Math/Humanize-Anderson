import Critical.AlarmHalfCheck

/-! Any two meshes with the same cutoff have identical completed
arcs up to a possible repeated endpoint. The repeated face is contained
in the singleton last arc of the other mesh. -/
noncomputable section
namespace Critical.Shield.Method.Half
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Shield Shield.Method Shield.Alarm Topology
open scoped FixedMass NNReal ContinuousMap InnerProductSpace
local instance alarmHalfRepeatInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


def twice (r : Mesh q.setup N τ) : Mesh q.half.setup (2*N) τ where
  k := r.k
  t := r.t
  start := r.start
  stop := by rw [r.stop,show -2*(β/2)*(2*N) = -2*β*N by ring]
  pos := r.pos
  unit := r.unit
  step := r.step
  full := r.full
  count := by
    change (r.k:ℝ) ≤ q.setup.loss.K*(2*N)
    linarith only [r.count,Nat.cast_nonneg (α := ℝ) r.k]

variable (m W) (a : RealAxis.HeatSymbol) (hn' : 0 < n) (u : Sample (Space Ω))

theorem same (j : ℕ) :
    (m.rule W r a n).state r hn' u j =
      (m.half.rule W (twice r) a n).state (twice r) hn' u j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Rule.state,Rule.state,ih]
    exact update (r := r) (s := twice r) (j := j) m W a hn' _ rfl

variable (φ hG hn r₁ c x)
local notation "leftCourse" => physical W φ m L B N ρ c x hG hn r₁
local notation "rightCourse" => physical W φ m.half L B (2*N) ρ c x hG hn (twice r₁)

theorem reencode (j : ℕ) : (leftCourse).pre j = (rightCourse).pre j := by
  let d := sample φ (Seed.copy W 0) B ρ c (matrixKinetic G hG)
  let a := matrixHeat G hG
  let f := m.rule W r₁ a ⌊ρ.length⌋₊
  let g := m.half.rule W (twice r₁) a ⌊ρ.length⌋₊
  change (f.flow r₁ hn d).before d j = (g.flow (twice r₁) hn d).before d j
  rw [Rule.before,Rule.before]
  exact same (r := r₁) m W a hn d j

theorem same_height (j : ℕ) (t : ℝ) :
    heightAt leftCourse P j t = heightAt rightCourse P j t := by
  unfold heightAt courseField
  rw [reencode (m := m) (W := W) (φ := φ) (hG := hG) (hn := hn) (r₁ := r₁)
    (x := x) (c := c) j]
  rfl

variable {m W φ hG hn r₁ c x}

theorem all_before {s : Mesh q.setup N (micro L B ρ)}
    (hb : ∀ i ≤ r₁.k, ∀ t ∈ r₁.arc i, |heightAt leftCourse P i t| < A*ρ.variance) :
    BeforeCap P A (physical W φ m L B N ρ c x hG hn s) := by
  intro i hi _ t ht
  change i < s.k at hi
  rw [height (s₁ := twice r₁) (m := m) (W := W) (φ := φ) (hG := hG) (hn := hn)
    (r₁ := s) (x := x) (c := c) le_rfl hi t]
  rw [← same_height (m := m) (W := W) (φ := φ) (hG := hG) (hn := hn) (r₁ := r₁)
    (x := x) (c := c) i t]
  exact hb i (common s (twice r₁) le_rfl hi).1 t (included s (twice r₁) le_rfl hi ht)

end Critical.Shield.Method.Half

