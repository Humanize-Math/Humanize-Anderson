import Critical.AnnulusRepresent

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


structure Gauss (P : Measure Ω) (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H] where
  read : H → Ω → ℝ
  measurable : ∀ u, Measurable (read u)
  linear : ∀ u v : H, ∀ᵐ z ∂P, read (u+v) z = read u z + read v z
  scalar : ∀ t : ℝ, ∀ u, ∀ᵐ z ∂P, read (t • u) z = t * read u z
  char : ∀ u t, testedCharacteristic P (read u) t = centeredGaussianChar (‖u‖^2) t

namespace Gauss

variable [IsProbabilityMeasure P] (d : Gauss P H)

def ofWhite (W : WhiteNoiseLaw ξ P) : Gauss P (Lp ℝ 2 ξ) where
  read := W.evaluate
  measurable := W.measurable_evaluate
  linear u v := by
    have hh := W.ae_evaluate_finset_smul Finset.univ (![1,1]) (![u,v])
    simpa [Fin.sum_univ_two,eq_comm] using hh
  scalar t u := by
    have hh := W.ae_evaluate_finset_smul Finset.univ (![t]) (![u])
    simpa [Fin.sum_univ_one,eq_comm] using hh
  char := W.testedCharacteristic_evaluate

theorem law (u : H) :
    P.map (d.read u) = gaussianReal 0 (‖u‖^2).toNNReal := by
  apply Measure.ext_of_charFun
  funext t
  rw [← testedCharacteristic_eq_charFun (d.measurable u),d.char,charFun_gaussianReal,
    centeredGaussianChar,Real.coe_toNNReal _ (sq_nonneg _)]
  congr 1
  push_cast
  ring

theorem orthogonal {u v : H} (ho : ⟪u,v⟫_ℝ = 0) :
    P.map (d.read (u+v)) = (P.prod P).map (fun p => d.read u p.1 + d.read v p.2) := by
  have hm : Measurable (fun p : Ω × Ω => d.read u p.1 + d.read v p.2) := ((d.measurable u).comp measurable_fst).add ((d.measurable v).comp measurable_snd)
  apply Measure.ext_of_charFun
  funext t
  rw [← testedCharacteristic_eq_charFun (d.measurable _),
    ← testedCharacteristic_eq_charFun hm,d.char]
  let a (x : Ω) : ℂ := Complex.exp ((↑(t*d.read u x) : ℂ)*Complex.I)
  let b (y : Ω) : ℂ := Complex.exp ((↑(t*d.read v y) : ℂ)*Complex.I)
  have he (p : Ω × Ω) :
      Complex.exp ((↑(t*(d.read u p.1 + d.read v p.2)) : ℂ)*Complex.I) = a p.1*b p.2 := by
    simp only [mul_add,Complex.ofReal_add,add_mul,Complex.exp_add,a,b]
  change _ = ∫ p, Complex.exp ((↑(t*(d.read u p.1 + d.read v p.2)) : ℂ)*Complex.I) ∂P.prod P
  simp_rw [he]
  rw [integral_prod_mul]
  change _ = testedCharacteristic P (d.read u) t * testedCharacteristic P (d.read v) t
  rw [d.char,d.char,norm_add_sq_real,ho]
  unfold centeredGaussianChar
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

variable [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E]
    [BorelSpace B] [SecondCountableTopology B] [CompleteSpace B]

theorem split {Y : Ω → B} (hx : Measurable X) (hy : Measurable Y)
    (pair : ∀ l : E →L[ℝ] ℝ, ∀ r : B →L[ℝ] ℝ,
      ∃ u v : H, ⟪u,v⟫_ℝ = 0 ∧ (∀ᵐ z ∂P, d.read u z = l (X z)) ∧
        ∀ᵐ z ∂P, d.read v z = r (Y z)) :
    P.map (fun z => (X z,Y z)) = (P.map X).prod (P.map Y) := by
  refine law_of_dual fun L => ?_
  let l := L.comp (ContinuousLinearMap.inl ℝ E B)
  let r := L.comp (ContinuousLinearMap.inr ℝ E B)
  obtain ⟨u,v,ho,h₁,h₂⟩ := pair l r
  have hL (a : E) (b : B) : L (a,b) = l a + r b := by
    change L (a,b) = L (a,0) + L (0,b)
    rw [← map_add]
    simp
  rw [Measure.map_map L.continuous.measurable (hx.prodMk hy),Measure.map_prod_map _ _ hx hy,
    Measure.map_map L.continuous.measurable (hx.prodMap hy)]
  refine Eq.trans ?_ ((d.orthogonal ho).trans ?_)
  · apply Measure.map_congr
    filter_upwards [h₁,h₂,d.linear u v] with z h₁' h₂' hh
    change L (X z,Y z) = d.read (u+v) z
    rw [hh,h₁',h₂',hL]
  · apply Measure.map_congr
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae h₁,
      Measure.quasiMeasurePreserving_snd.ae h₂] with p hp hq
    change d.read u p.1 + d.read v p.2 = L (X p.1,Y p.2)
    rw [hp,hq,hL]

end Gauss
end Critical.Tangent.Cylindrical

