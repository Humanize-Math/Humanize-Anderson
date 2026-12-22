import Critical.TransitBandInner

/-! When both records have the same cutoff and kinetic matrix,
a small difference of readings forces a small difference of their
bare masses. Only the two endpoints require a prefix estimate. -/

noncomputable section
namespace Critical.Trajectory.Chart
open PAM4D FixedMass MeasureTheory Modes Readout Shield Shield.Method Filter Set
open scoped FixedMass InnerProductSpace Interval Topology
local instance transitBandSameInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


variable {p z : Record.Box}

private theorem on_matching_data (i i' : Cutoff) (G G' : KineticMatrix)
    (hg : matrixCube G (1/8)) (hg' : matrixCube G' (1/8))
    (hi : i = i') (hG : G = G') {L N : ℝ} :
    RunsIn W φ (BeforeCap (m:=m) P A) L B N i a (i.y*Real.sqrt G.det/N-1) hg →
    RunsIn W φ (BeforeCap (m:=m) P A) L B N i' a (i'.y*Real.sqrt G'.det/N-1) hg' := by
  subst i' G'
  exact id

theorem FibreEnd.same (h : q.FibreEnd φ W d B s m J R k p a)
    (he : q.Same k p z) : q.FibreEnd φ W d B s m J R k z a := by
  have hh := h.2.1
  unfold Record.Point.g at hh
  rw [he.1] at hh
  exact ⟨h.1,hh,on_matching_data _ _ _ _ _ _ he.1 he.2 h.2.2⟩

theorem EndSegments.same (h : q.EndSegments φ W d B s m J A j)
    (hk : j ≤ k) (hL : q.L = 2)
    (hu : 1/4*scale j^(-q.η) ≤ 1/2)
    (w : Gauge W φ m B (scale k)) (he : w.Agrees (q.radialChoice d B s))
    (hw : w.Works J (8*R)) (hri : w.Ridge J (8*R) T)
    (hn : 1/Real.sqrt (scale k) ≤ 2*d.s.β/1000)
    (hR : 1 ≤ R) (hr : 5*(8*R) ≤ A)
    (hc : q.ShortClock (q.point k z))
    (ha : q.FibreEnd φ W d B s m J R k p (q.point k p).c)
    (hb : q.FibreEnd φ W d B s m J R k z (q.point k z).c)
    (hgap : |q.localMean φ W d B s m k z-q.localMean φ W d B s m k p| ≤
      Real.sqrt (d.s.β/2)/2)
    (hs : q.Same k p z) :
    |(q.point k p).c-(q.point k z).c| ≤ Real.sqrt (d.s.β/2) := by
  have hi := h.between hk z hL hu w he hw hri hn hR hr hc (ha.same hs) hb
  have hline := h.fibre hk _ hc ha.1 hb.1 hi
  have hpos := scale_pos k
  have hβ := mul_pos s.beta hpos
  have hp : 1 ≤ (scale k/(d.s.β*scale k))^(1/4:ℝ) := by
    refine Real.one_le_rpow ?_ (by norm_num)
    rw [le_div_iff₀ hβ,one_mul]
    exact mul_le_of_le_one_left hpos.le s.short
  apply hline.displacement hβ hpos hu
  dsimp only [localMean] at hgap
  rw [hs.1,hs.2] at hgap
  exact hgap.trans (div_le_div_of_nonneg_right
    (le_mul_of_one_le_left (Real.sqrt_nonneg _) hp) (by norm_num))

end Critical.Trajectory.Chart
