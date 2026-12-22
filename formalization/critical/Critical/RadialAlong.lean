import Critical.RadialSeries
import Critical.RadialMatrix

/-! A family of physical records on a common time mesh. Only the
times have to coincide. The proof fields of the meshes may differ. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 650000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B L : ℝ} {q : Plan β} {m : Method q.setup}
  {f : ℝ → Course (Space Ω) m} {D : Set ℝ} {i : Cutoff}
  {r : Mesh q.setup N (micro (L+1) B i)} {p : ℝ → Record.Point N L}


def Along (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (q : Plan β) (m : Method q.setup) (L B : ℝ)
    (f : ℝ → Course (Space Ω) m) (D : Set ℝ) : Prop :=
  ∃ (N : ℝ) (i : Cutoff) (r : Mesh q.setup N (micro (L+1) B i)) (p : ℝ → Record.Point N L),
    ContinuousOn (fun z => (p z).c) D ∧ ContinuousOn (fun z => (p z).g) D ∧
    (∀ u v, ContinuousOn (fun z => (p z).G u v) D) ∧
    ∀ z ∈ D, (p z).i.ε = i.ε ∧ ∃ (r' : Mesh q.setup N (micro (L+1) B (p z).i))
      (h : Start φ (Seed.copy W 0) q.setup (L+1) B N (p z).i),
      r'.k = r.k ∧ r'.t = r.t ∧ Fits q.setup N ⌊(p z).i.length⌋₊ m.width.B ∧
      Principal (p z).kinetic ∧ β ≤ 10*q.δ ∧ f z = course W φ q m (p z) r' h (p z).c

namespace Along
open VaryMass

theorem same_mesh {τ τ' : ℝ} {s : Setup β}
    (r : Mesh s N τ) (r' : Mesh s N τ') (hk : r'.k = r.k) (ht : r'.t = r.t) :
    τ' = τ ∧ r'.logPoint = r.logPoint ∧ ∀ j, r'.arc j = r.arc j := by
  have he : τ' = τ := by rw [← r'.start,ht,r.start]
  have hc : r'.logPoint = r.logPoint := by
    funext j
    rw [Mesh.logPoint,Mesh.logPoint,hk,ht]
  exact ⟨he,hc,fun j => by rw [Mesh.arc,Mesh.arc,hc]⟩

theorem phase_eq {τ τ' n n' : ℝ} {s : Setup β}
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)) (m : Method s)
    (r : Mesh s N τ) (r' : Mesh s N τ') (hk : r'.k = r.k) (ht : r'.t = r.t)
    (hn : 0 < n) (hn' : 0 < n') (he : n' = n)
    (a : RealAxis.HeatSymbol) (b : Sample (Space Ω)) (j : ℕ) :
    VaryMass.phase r hn (m.rule W r a n) b j = VaryMass.phase r' hn' (m.rule W r' a n') b j := by
  have hc := (same_mesh r r' hk ht).1
  subst τ' n'
  have hr : r' = r := by
    cases r
    cases r'
    simp only at hk ht
    subst_vars
    rfl
  subst r'
  rfl

def face {τ : ℝ} (r : Mesh q.setup N τ) : Cap.Faces where
  k := r.k
  r := r.logPoint
  ordered := r.logPoint_mono
  terminal := by
    rw [Mesh.logPoint,Mesh.logPoint,min_self,min_eq_right (Nat.le_succ _)]

def path (p : ℝ → Record.Point N L)
    (hG : ∀ u v, ContinuousOn (fun z => (p z).G u v) D) : VaryMatrix.Path D where
  G z := (p z).G
  cube z := matrixCube_of_upper (p z).symm (p z).cube
  cont := hG

end Along

end Critical.Shield.Method.Vary
