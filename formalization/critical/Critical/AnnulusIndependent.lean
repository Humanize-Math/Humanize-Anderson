import Critical.AnnulusPerp

/-! Orthogonal Gaussian coordinates give independent Banach-valued blocks. -/
noncomputable section
namespace Critical.Tangent.Cylindrical
open PAM4D FixedMass TopologicalSpace Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal InnerProductSpace
set_option maxHeartbeats 230000

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {Ξ : Type} [MeasurableSpace Ξ] {ξ : Measure Ξ} {W : WhiteNoiseLaw ξ P}
    {X : Ω → E} {J : Lp ℝ 2 ξ →L[ℝ] E}


variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B] [MeasurableSpace B]


variable [CompleteSpace H] {d : Gauss P H} {I : H →L[ℝ] B} {a : H}
  {T : Ω → B} {k : Lp ℝ 2 ξ →ₗᵢ[ℝ] H}


namespace Projection
variable [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E]
    [BorelSpace B] [SecondCountableTopology B] [CompleteSpace B]
    [IsProbabilityMeasure P] (p : Projection d T I a k X J)


omit [SecondCountableTopology E] [CompleteSpace E] [CompleteSpace B] [IsProbabilityMeasure P] in
theorem exterior_measurable : Measurable p.exterior :=
  (p.test.measured.sub (p.F.continuous.measurable.comp p.localTest.measured)).sub
    ((d.measurable a).smul (measurable_const (a:=I a)))

theorem first :
    P.map (fun z => (p.exterior z,X z)) =
       (P.map p.exterior).prod (P.map X) := by
  refine d.split p.exterior_measurable p.localTest.measured fun l r => ?_
  exact ⟨p.complement l,k (probe J r),p.outside l _,p.reads l,p.code r⟩

theorem scalar :
    P.map (fun z => ((p.exterior z,X z),d.read a z)) =
      ((P.map p.exterior).prod (P.map X)).prod (gaussianReal 0 1) := by
  have hn : P.map (d.read a) = gaussianReal 0 1 := by rw [d.law,p.norm]; simp
  rw [← p.first,← hn]
  refine d.split (p.exterior_measurable.prodMk p.localTest.measured) (d.measurable a)
    fun L r => ?_
  let l := L.comp (ContinuousLinearMap.inl ℝ B E)
  let m := L.comp (ContinuousLinearMap.inr ℝ B E)
  have he (u : B) (v : E) : L (u,v) = l u + m v := by
    change L (u,v) = L (u,0) + L (0,v)
    rw [← map_add]
    simp
  refine ⟨p.complement l + k (probe J m), r 1 • a,?_,?_,?_⟩
  · rw [real_inner_smul_right,inner_add_left,p.orthogonal,p.perpendicular]
    ring
  · filter_upwards [p.reads l,p.code m,d.linear (p.complement l) (k (probe J m))]
      with z hl hm hz
    rw [hz,hl,hm,he]
  · filter_upwards [d.scalar (r 1) a] with z hz
    rw [hz,mul_comm,← smul_eq_mul,← map_smul,smul_eq_mul,mul_one]

def factors : Factorization P (P.map p.exterior) (P.map X) where
  env := p.exterior
  code := X
  scalar := d.read a
  law := ⟨(p.exterior_measurable.prodMk p.localTest.measured).prodMk (d.measurable a),p.scalar⟩

end Projection
end Critical.Tangent.Cylindrical

