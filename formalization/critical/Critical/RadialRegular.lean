import Critical.RadialMoving
import Critical.RadialJointChanges

/-! Regularity of a recorded physical passage at fixed cutoff and
mesh with varying mass, noise strength and kinetic matrix. -/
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


namespace Along

variable {a : Course (Space Ω) m} {b : Record.Point N L} {j : ℕ}

theorem At.bound (h : At W φ m r b a) (hj : j ≤ r.k) (z : ℕ → Ω) :
    ‖(snapshot W a j).V z‖ ≤ q.setup.potential/micro (L+1) B i := by
  obtain ⟨_,r',h,hk,ht,fit,hp,_,rfl⟩ := h
  have hj' : j ≤ r'.k := by rwa [hk]
  rw [← (same_mesh r r' hk ht).1]
  exact Alarm.physical_bound W φ m (matrixCube_of_upper b.symm b.cube) h.good.2.1.1
    r' fit h hp (point_mass b.size.length b.mass) 0 (restore W z) j hj'

theorem At.arc (h : At W φ m r b a) (hj : j ≤ r.k) {u : ℝ} (hu : u ∈ r.arc j) :
    (∃ y : Contact (ℕ → Ω) β, y.a = Readout.reference b ∧ y.b = snapshot W a j ∧ -y.s = u) ∧
    heightAt a P j u = arcMean (Readout.reference b) (snapshot W a j) (Seed.product P) u := by
  obtain ⟨_,r',h,hk,ht,fit,hp,hd,rfl⟩ := h
  have hj' : j ≤ r'.k := by rwa [hk]
  have hu' : u ∈ r'.arc j := by rwa [(same_mesh r r' hk ht).2.2]
  exact ⟨⟨m.physicalContact W φ q b r' h (r'.onArc hj' hu') fit hp hd,
      rfl,rfl,neg_neg _⟩,
    Vary.height W φ q m b r' h fit hp hd hj' b.c b.mass hu'⟩

theorem joint (h : ∀ x ∈ D, At W φ m r (p x) (f x))
    (hc : ContinuousOn (fun x => (p x).c) D) (hg : ContinuousOn (fun x => (p x).g) D)
    (hG : ∀ u v, ContinuousOn (fun z => (p z).G u v) D) (hj : j ≤ r.k) :
    ContinuousOn (fun z : ℝ × ℝ => heightAt (f z.1) P j z.2)
      (D ×ˢ r.arc j) := by
  have hh : 0 < micro (L+1) B i := (r.pos 0).trans_eq r.start
  have hu : ∀ u ∈ r.arc j, radiusTime u ≤ Real.exp (-2*β*N) := by
    intro x hx
    have hu := (r.onArc hj hx).short
    change RealAxis.HeatSymbol.time (-x) ≤ _ at hu
    rwa [RealAxis.HeatSymbol.time,neg_neg] at hu
  have hy : ∀ x ∈ D, ∀ u ∈ r.arc j, ∃ y : Contact (ℕ → Ω) β,
      y.a = (path p hG).symbol x ∧ y.b = snapshot W (f x) j ∧ -y.s = u :=
    fun x hx _ hx' => ((h x hx).arc hj hx').1
  have hm := VaryMatrix.mean_joint (b := fun x => snapshot W (f x) j) (path p hG)
    (Seed.product P) (div_nonneg q.setup.bound hh.le)
    (fun x hx => (h x hx).bound hj) hu hy (potentials h hc hg hG hj)
  exact hm.congr (fun z hz => ((h z.1 hz.1).arc hj hz.2).2)

theorem regular (h : Along W φ q m L B f D) :
    ∃ v : MeanPath.Series m P D, ∀ z ∈ D, v.course z = f z := by
  obtain ⟨N,i,r,p,hc,hg,hG,h⟩ := h
  have he (z) (hz : z ∈ D) : At W φ m r (p z) (f z) := h z hz
  have hv : ContinuousOn (fun z => (f z).i.variance) D := by
    refine (hg.pow 2).congr ?_
    intro z hz
    exact congrArg Cutoff.variance (he z hz).same.2.2
  let v : MeanPath.Series m P D :=
    { course := f
      mesh := face r
      size := fun z hz => (he z hz).same.1
      clocks := fun z hz => (he z hz).same.2.1
      variance := hv
      joint := fun _ hj => joint he hc hg hG hj }
  exact ⟨v,fun _ _ => rfl⟩

end Along

end Critical.Shield.Method.Vary
