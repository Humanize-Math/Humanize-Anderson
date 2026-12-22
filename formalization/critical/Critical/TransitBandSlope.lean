import Critical.TransitBandFibre

/-! The derivative estimate is applicable on each inner interval of
the mass fibre, with its right endpoint as the reference mass. -/

noncomputable section
namespace Critical.Trajectory.Chart
open PAM4D FixedMass MeasureTheory Modes Readout Shield Shield.Method Filter Set
open scoped FixedMass InnerProductSpace Interval Topology
local instance transitBandSlopeInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


theorem MassSlope.falls {F : ℝ → ℝ} {r N α : ℝ}
    (h : MassSlope F r N α a b) (hr : 0 < r) (hn : 0 < N)
    (ha : α ≤ 1) (hab : a ≤ b) : F b ≤ F a := by
  have he := h.secant hr hn
  rw [abs_of_nonneg (sub_nonneg.mpr hab)] at he
  have ht := (abs_le.mp he).1
  have hp := mul_nonneg (Real.rpow_nonneg (div_nonneg hn.le hr.le) (1/4:ℝ)) (sub_nonneg.mpr hab)
  linarith only [ht,mul_le_of_le_one_left hp ha]

theorem EndSegments.fibre (h : q.EndSegments φ W d B s m J A j)
    (hk : j ≤ k) (p : Record.Point (scale k) q.L)
    (hc : q.ShortClock p) (ha : |a| ≤ q.L*Real.exp (2*scale k))
    (hb : |b| ≤ q.L*Real.exp (2*scale k))
    (hf : q.SafeMasses φ W d B s m J A p k (uIoo a b)) :
    MassSlope (q.physicalMean φ W d B s m (q.radialChoice d B s) k p.i p.G)
      (d.s.β*scale k) (scale k) (1/4*scale j^(-q.η)) a b := by
  let z : Record.Point (scale k) q.L := { p with c := b, mass := hb }
  have hn := scale_pos k
  exact h k hk z le_rfl (by linarith only [hn]) a ha hc hf

theorem EndSegments.fibre_falls (h : q.EndSegments φ W d B s m J A j)
    (hk : j ≤ k) (z : Record.Box) (hL : q.L = 2)
    (hu : 1/4*scale j^(-q.η) ≤ 1/2)
    (w : Gauge W φ m B (scale k)) (he : w.Agrees (q.radialChoice d B s))
    (hn : 1/Real.sqrt (scale k) ≤ d.s.β/256)
    (hr : 5*R ≤ A) (hab : a ≤ b)
    (hc : q.ShortClock (q.point k z))
    (hm : ∀ t ∈ Icc a b, |t| ≤ q.L*Real.exp (2*scale k))
    (ht : ∀ t ∈ Icc a b, |t-1| < J*(q.point k z).g^2/(q.point k z).i.ε^2)
    (hs : ∀ t ∈ Icc a b, Safe d.s.β J (scale k) (massFibre k z t))
    (hi : ∀ t ∈ Icc a b,
      Interior (w.sample (massFibre k z t)) P R (w.stopped R T (massFibre k z t))) :
    w.mark (massFibre k z b) ≤ w.mark (massFibre k z a) := by
  have h₁ := left_mem_Icc.mpr hab
  have h₂ := right_mem_Icc.mpr hab
  have hv : q.SafeMasses φ W d B s m J A (q.point k z) k (uIoo a b) := by
    rw [uIoo_of_le hab]
    exact ⟨fun t hh => ht t (Ioo_subset_Icc_self hh),fun t hh =>
      Gauge.fibre_runs w q.hL hL (hm t (Ioo_subset_Icc_self hh)) hr (hi t (Ioo_subset_Icc_self hh))⟩
  rw [Gauge.fibre_mark q d w hL he hn (hm b h₂) (hs b h₂),
    Gauge.fibre_mark q d w hL he hn (hm a h₁) (hs a h₁)]
  exact (h.fibre hk _ hc (hm a h₁) (hm b h₂) hv).falls (mul_pos s.beta (scale_pos _))
    (scale_pos _) (by linarith only [hu]) hab

end Critical.Trajectory.Chart
