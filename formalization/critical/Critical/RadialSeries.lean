import Critical.RadialJoint
import Critical.RadialPhysical

/-! A continuous family of physical experiments at fixed kinetic
matrix, cutoff and schedule. The whole mass interval is included. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance radialSeriesFacts : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier)
  {β N K B L : ℝ} (q : Plan β) (m : Method q.setup)
  (p : Record.Point N L) (r : Mesh q.setup N (micro (L+1) B p.i))
  (h : Start φ (Seed.copy W 0) q.setup (L+1) B N p.i)

open Alarm Topology



namespace Vary
open Alarm.Mass VaryMass

variable (ht : Fits q.setup N ⌊p.i.length⌋₊ m.width.B) (hp : Principal p.kinetic)
  (hd : β ≤ 10*q.δ) {D : Set ℝ} (hm : ∀ c ∈ D, |c| ≤ L*Real.exp (2*N))
  {j : ℕ}


include ht hp hd hm in
theorem joint (hj : j ≤ r.k) :
    ContinuousOn (fun z : ℝ × ℝ => heightAt (course W φ q m p r h z.1) P j z.2)
      (D ×ˢ r.arc j) := by
  have hh : 0 < micro (L+1) B p.i := (r.pos 0).trans_eq r.start
  have hu : ∀ u ∈ r.arc j, radiusTime u ≤ Real.exp (-2*β*N) := by
    intro x hx
    have hu := (r.onArc hj hx).short
    change RealAxis.HeatSymbol.time (-x) ≤ _ at hu
    rwa [RealAxis.HeatSymbol.time,neg_neg] at hu
  have hy : ∀ c ∈ D, ∀ u ∈ r.arc j, ∃ y : Contact (ℕ → Ω) β,
      y.a = Readout.reference p ∧ y.b = before W φ q m p r h j c ∧ -y.s = u := by
    intro c hc x hx
    exact ⟨m.physicalContact W φ q (atMass p c (hm _ hc)) r h
      (r.onArc hj hx) ht hp hd,rfl,rfl,neg_neg _⟩
  have hc := mean_joint (Readout.reference p) (Seed.product P) (div_nonneg q.setup.bound hh.le)
    (bounded W φ q m p r h ht hp hm hj) hu hy (potentials W φ q m p r h ht hp hm hj)
  exact hc.congr (fun z hz => height W φ q m p r h ht hp hd hj z.1 (hm _ hz.1) hz.2)

def faces (r : Mesh q.setup N (micro (L+1) B p.i)) : Cap.Faces where
  k := r.k
  r := r.logPoint
  ordered := r.logPoint_mono
  terminal := by
    rw [Mesh.logPoint,Mesh.logPoint,min_self,min_eq_right (Nat.le_succ _)]

def series (ht : Fits q.setup N ⌊p.i.length⌋₊ m.width.B) (hp : Principal p.kinetic)
    (hd : β ≤ 10*q.δ) (hm : ∀ c ∈ D, |c| ≤ L*Real.exp (2*N)) :
    MeanPath.Series m P D where
  course := course W φ q m p r h
  mesh := faces q p r
  size _ _ := rfl
  clocks _ _ := rfl
  variance := show ContinuousOn (fun _ : ℝ => p.i.variance) D from continuousOn_const
  joint _ hj := joint W φ q m p r h ht hp hd hm hj

include ht hp hd hm in
theorem admissible {J : ℝ} (hx : |p.i.y*Real.sqrt p.G.det/p.i.length - 1| ≤ 2*β/1000)
    (hG : matrixCube p.G (1/Real.sqrt p.i.length))
    {c : ℝ} (hc : c ∈ D) (hw : |c-1| < J*p.i.variance/p.i.ε^2) :
    AdmissibleRecord W φ q m L B J (course W φ q m p r h c) :=
  ⟨N,atMass p c (hm c hc),r,h,ht,hp,hd,hw,hx,hG,rfl⟩

end Vary
end Critical.Shield.Method
