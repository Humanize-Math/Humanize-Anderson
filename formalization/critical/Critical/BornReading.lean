import Critical.BornMeasurement

/-! Reduction of the microscopic reading to one frozen contact
and estimates of the explicit resolvent error. -/
noncomputable section
namespace Critical.Trajectory
open Filter MeasureTheory Set TwoLoop Modes FixedMass
open scoped Topology
set_option maxHeartbeats 320000

variable {N M K t J β δ B : ℝ} {e f : Endpoint} {G Q : KineticMatrix}
    {x : Body} {m : UnitTorusMollifier}

open TwoLoop.Return FirstContact PAM4D
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {C : ℝ} {i : Cutoff} {Z : KineticMatrix}

open FirstContact.Outer
open scoped FixedMass InnerProductSpace
variable {κ : ℝ} (y : Contact Ω κ)
local notation "μ" => (P : Measure Ω)

structure InitialError (P : ProbabilityMeasure Ω) (e : Endpoint) (K N δ : ℝ)
    (R : Ω → UnitTorusOperator) : Prop where
  mass : |e.microscopicSquare*(∫ z, probeValue R 0 z ∂(P : Measure Ω)).re| <
    e.q*(K*N^(-δ))/6144
  square : (∫ z, ‖centeredRead P (probeValue R 0) z‖^2 ∂(P : Measure Ω)) <
    e.q*(e.q*N^(-δ)/16384)^2
  kinetic : ∀ l j, |cosine P (probeValue R) l j| < e.q*(K*N^(-δ))/4096/2

theorem frozen_center (h : matrixCube Q (1/8)) (hy : y.a = matrixHeat Q h)
    (hc : 0 ≤ C) (hv : ∀ z, ‖y.b.V z‖ ≤ C) (hg : e.q = x.2.1^2) (ht : e.microscopicSquare = y.S)
    (hm : e.b₀ = ProbabilityTheory.variance (Shield.Alarm.Kernel.constant y.field) μ)
    (hb : |(y.mean P 0 0).re+e.D/8*e.b₀| ≤ e.q*(K*N^(-δ))/6144)
    (hr : InitialError P e K N δ (remainder m W i y x.2.1 x.1)) :
    CenterComparison P e K N δ (probeValue y.field 0)
      (diagValue m W i h e.microscopicSquare x.2.1 e.q x.1 0) := by
  obtain ⟨hi,hs⟩ := diagonal_int 0 y hc hv P
  refine ⟨hi,hs,(measured_variance y P).trans hm.symm,?_,?_,?_⟩
  · rw [ht,measured_mean]
    exact hb
  · rw [ht,hg,← Complex.sub_re,error_integral m W i _ y h hy hc hv]
    simpa only [ht,hg] using hr.mass
  · simp_rw [ht,hg,error_center m W i _ y h hy hc hv]
    simpa only [hg] using hr.square

theorem frozen_reading (h : matrixCube Q (1/8)) (hy : y.a = matrixHeat Q h)
    (hc : 0 ≤ C) (hv : ∀ z, ‖y.b.V z‖ ≤ C) (hg : e.q = x.2.1^2) (ht : e.microscopicSquare = y.S)
    (hm : e.b₀ = ProbabilityTheory.variance (Shield.Alarm.Kernel.constant y.field) μ)
    (hb : |(y.mean P 0 0).re+e.D/8*e.b₀| ≤ e.q*(K*N^(-δ))/6144)
    (hr : InitialError P e K N δ (remainder m W i y x.2.1 x.1))
    (hw : Window N (Real.exp (e.run.time 0 + e.L)))
    (hu : (Real.exp (e.run.time 0 + e.L)^2)^2 ≤ N^(1/8:ℝ))
    (hi : i.ε = Real.exp (-e.L)) (hQ : matrixCube Q (2/Real.sqrt N))
    (he : e.run.value 0 = Real.sqrt (Body.G x+measuredMatrix P (probeValue y.field)).det/
      (d₀*e.b₀)) (ho : Nonempty (e.run.Observations K N δ)) :
    OperatorReading m W e x K N δ := by
  refine ⟨hw,hu,⟨i,Q,h,y.field,hi,hQ,frozen_center y h hy hc hv hg ht hm hb hr,he,?_⟩,ho⟩
  intro l j
  rw [ht,hg,error_cosine m W i y h hy hc hv]
  simpa only [hg] using hr.kinetic l j

end Critical.Trajectory
