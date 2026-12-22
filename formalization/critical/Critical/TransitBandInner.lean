import Critical.TransitBandSlope

/-! No smallness of the difference of the two bare masses is used
here. Two prefix estimates at the upper scale suffice to control
the entire mass interval on every mesh at that scale. -/

noncomputable section
namespace Critical.Trajectory.Chart
open PAM4D FixedMass MeasureTheory Modes Readout Shield Shield.Method Filter Set
open scoped FixedMass InnerProductSpace Interval Topology
local instance transitBandInnerInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 560000
set_option synthInstance.maxHeartbeats 95000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (q : Chart) (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (d : LocalPlan (q.rate/2)) (B : ℝ) (s : Seed.Plan d.s.β) (m : Method s.setup)


open Alarm Trajectory.FirstContact
variable {J A R : ℝ} {e : TailRange} {rates : Contact.Rates}


open Vary MeanPath Body
variable {q φ W d B s m} {k j : ℕ} {a b T : ℝ}


def FibreEnd (q : Chart) (φ : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (d : LocalPlan (q.rate/2)) (B : ℝ) (s : Seed.Plan d.s.β) (m : Method s.setup)
    (J R : ℝ) (k : ℕ) (z : Record.Box) (t : ℝ) : Prop :=
  let p := q.point k z
  |t| ≤ q.L*Real.exp (2*scale k) ∧ |t-1| < J*p.g^2/p.i.ε^2 ∧
  RunsIn W φ (BeforeCap (m:=m) P (4*((3/2)*R))) (q.L+1) B (scale k) p.i t
    (p.i.y*Real.sqrt p.G.det/scale k-1) (matrixCube_of_upper p.symm p.cube)

theorem EndSegments.between (h : q.EndSegments φ W d B s m J A j)
    (hk : j ≤ k) (z : Record.Box) (hL : q.L = 2)
    (hu : 1/4*scale j^(-q.η) ≤ 1/2)
    (w : Gauge W φ m B (scale k)) (he : w.Agrees (q.radialChoice d B s))
    (hw : w.Works J (8*R)) (hri : w.Ridge J (8*R) T)
    (hn : 1/Real.sqrt (scale k) ≤ 2*d.s.β/1000)
    (hR : 1 ≤ R) (hr : 5*(8*R) ≤ A)
    (hc : q.ShortClock (q.point k z))
    (ha : q.FibreEnd φ W d B s m J R k z a)
    (hb : q.FibreEnd φ W d B s m J R k z b) :
    q.SafeMasses φ W d B s m J A (q.point k z) k (uIoo a b) := by
  let p := q.point k z
  let f := massFibre k z
  have hm (t : ℝ) (ht : t ∈ uIcc a b) : |t| ≤ q.L*Real.exp (2*scale k) :=
    abs_le.mpr ⟨(le_min (abs_le.mp ha.1).1 (abs_le.mp hb.1).1).trans ht.1,
      ht.2.trans (max_le (abs_le.mp ha.1).2 (abs_le.mp hb.1).2)⟩
  have ht (t : ℝ) (h : t ∈ uIcc a b) : |t-1| < J*p.g^2/p.i.ε^2 :=
    massFibre_between ha.2.1 hb.2.1 h
  have hs (t : ℝ) (hh : t ∈ uIcc a b) : Safe d.s.β J (scale k) (f t) :=
    massFibre_safe z q.hL hL t (hm t hh) hn hc.1 hc.2 (ht t hh)
  have hv (t : ℝ) (hh : t ∈ uIcc a b) : (w.sample (f t)).i.variance = p.i.variance :=
    congrArg Cutoff.variance (massFibre_data z q.hL hL t (hm t hh)).2.1
  have hu' (t : ℝ) (hh : t ∈ uIcc a b) (h : q.FibreEnd φ W d B s m J R k z t) :
      |w.stopped (8*R) T (f t)| ≤ 7/8*(8*R) :=
    hw.endpoint hR hri.gap (hs t hh) (w.fibre_before (z:=z) q.hL hL h.1 h.2.2)
  have hw' := hri.between hw p.i.variance_pos (massFibre_cont k z).continuousOn hs hv
    (hu' a left_mem_uIcc ha) (hu' b right_mem_uIcc hb)
    (fun l r hf ho => h.fibre_falls hk z hL hu w he (by linarith only [hn,s.beta]) hr ho hc
      (fun t hz => hm t (hf hz)) (fun t hz => ht t (hf hz)) (fun t hz => hs t (hf hz)))
  have hi : uIoo a b ⊆ uIcc a b := Ioo_subset_Icc_self
  exact ⟨fun t hh => ht t (hi hh),fun t hh =>
    Gauge.fibre_runs w q.hL hL (hm t (hi hh)) hr (hw' t (hi hh))⟩

end Critical.Trajectory.Chart
