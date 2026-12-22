import Critical.AnnulusAtlasJoint

/-! The joint record retains every local raw projection at every moving offset. -/
noncomputable section
namespace Critical.Tangent.Cylindrical
open PAM4D FixedMass TopologicalSpace Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ScoreNoise NNReal FixedMass InnerProductSpace ContinuousMap
local instance annularAtlasFieldFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 260000
set_option synthInstance.maxHeartbeats 120000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  {n : ℕ}
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))


namespace Raw
open Channel



local instance annularAtlasFieldSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance annularAtlasFieldBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩


variable {Γ : Type} [MeasurableSpace Γ]
variable {a : Fin n → Channel} {k : Γ → RealTorusL2 →ₗᵢ[ℝ] Directions n}

theorem projected_field (j : RealTorusL2 →ₗᵢ[ℝ] Directions n) (L : Tape a →L[ℝ] ℝ) :
    ∀ᵐ z ∂ν₀, scalarSample W (project j (probe (fullShift a) L)) z = L (Raw.localField W a j z) := by
  have he := (Raw.local_test W a j).linear L
  rw [Projection.local_probe,projection_probe] at he
  exact (scalarSample_ae W _).trans he

theorem moving_field (e : Moving k) (a : Fin n → Channel) :
    ∃ V : Γ × (ℕ → Ω) → Tape a, Measurable V ∧
      ∀ t, ∀ᵐ z ∂ν₀, V (t,z) = Raw.localField W a (k t) z := by
  refine joint_sections (P:=ν₀) (fun t => Raw.localField W a (k t)) ?_
  intro L
  refine ⟨fun p => scalarSample W (project (k p.1) (probe (fullShift a) L)) p.2,
    scalarSample_measurable W (e (probe (fullShift a) L)),fun t => ?_⟩
  exact projected_field W (a:=a) (k t) L


variable [StandardBorelSpace Ω] [Nonempty Ω]

def primitive (a : Fin n → Channel) (j : RealTorusL2 →ₗᵢ[ℝ] Directions n)
    (g : Tape a → ℝ) : (ℕ → Ω) → Directions n :=
  (Raw.local_test W a j).ou W (Raw.local_square W a j) g

def integralSample (X : (ℕ → Ω) → Tape a) (F : Tape a → ℝ)
    (u : Directions n) (z : ℕ → Ω) : ℝ :=
  ∫ p, F (spinPair (-p.2) (X z,X p.1)).1 * scalarSample W u p.1 ∂(ν₀).prod Turn.arc

theorem integralSample_ae {j : RealTorusL2 →ₗᵢ[ℝ] Directions n}
    {X : (ℕ → Ω) → Tape a} (hx : X =ᵐ[ν₀] Raw.localField W a j)
    {F : Tape a → ℝ} (hf : Measurable F) (hi : Integrable (fun z => F (X z)^2) ν₀)
    (L : Directions n →L[ℝ] ℝ) :
    ∀ᵐ z ∂ν₀, integralSample W X F (project j (L.adjoint 1)) z =
      L (primitive W a j F z) := by
  let c := Raw.local_test W a j
  let V := Raw.localField W a j
  letI : IsProbabilityMeasure ((ν₀).map V) := isProbabilityMeasure_map c.measured.aemeasurable
  let r := Classical.choice (c.have_fresh W (Raw.local_square W a j))
  have hs : Integrable (fun z => F z^2) ((ν₀).map V) := by
    refine (integrable_map_measure (hf.pow_const 2).aestronglyMeasurable
      c.measured.aemeasurable).mpr (hi.congr ?_)
    exact hx.mono fun _ he => congrArg (fun x => F x ^2) he
  let f := L.comp j.toContinuousLinearMap
  have he : j (f.adjoint 1) = project j (L.adjoint 1) := by
    apply congrArg j
    apply ext_inner_left ℝ
    intro x
    simp only [f,ContinuousLinearMap.adjoint_inner_right,ContinuousLinearMap.comp_apply]
  have hv := r.test_original c hf hs f
  rw [he] at hv
  filter_upwards [hv,hx] with z hz ht
  refine Eq.trans ?_ hz.symm
  apply integral_congr_ae
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hx,
    Measure.quasiMeasurePreserving_fst.ae (scalarSample_ae W (project j (L.adjoint 1)))]
    with p hp hq
  rw [ht,hp,hq]

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem integralSample_measurable {X : Γ × (ℕ → Ω) → Tape a}
    (hx : Measurable X) {F : Γ → Tape a → ℝ} (hf : Measurable (Function.uncurry F))
    {u : Γ → Directions n} (hu : StronglyMeasurable u) :
    Measurable (fun p : Γ × (ℕ → Ω) =>
      integralSample W (fun z => X (p.1,z)) (F p.1) (u p.1) p.2) := by
  let G (q : (Γ × (ℕ → Ω)) × ((ℕ → Ω) × ℝ)) :=
    F q.1.1 (spinPair (-q.2.2) (X q.1,X (q.1.1,q.2.1))).1 * scalarSample W (u q.1.1) q.2.1
  have hg : Measurable G := by
    have h₀ : Measurable (fun q : (Γ × (ℕ → Ω)) × ((ℕ → Ω) × ℝ) => (q.1.1,q.2.1)) :=
      measurable_fst.fst.prodMk measurable_snd.fst
    exact (hf.comp (measurable_fst.fst.prodMk ((spinPair_cont.measurable.comp
      (((hx.comp measurable_fst).prodMk (hx.comp h₀)).prodMk measurable_snd.snd.neg)).fst))).mul
        ((scalarSample_measurable W hu).comp h₀)
  exact (hg.stronglyMeasurable.integral_prod_right' (ν := (ν₀).prod Turn.arc)).measurable


end Raw
end Critical.Tangent.Cylindrical

