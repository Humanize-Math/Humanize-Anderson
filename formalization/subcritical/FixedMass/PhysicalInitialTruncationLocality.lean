import FixedMass.PhysicalInitialTruncationCells
import FixedMass.ScreeningIndependentCells
import FixedMass.PhysicalNonlinearMeshColour

/-! The unbounded initial truncation cell is a measurable functional
of exactly its local Gaussian sample. Disjoint noise enlargements give
joint independence within each physical mesh colour. -/

open Function MeasureTheory PAM4D ProbabilityTheory Set
open scoped FixedMass

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

private def regionalInitialTruncationCell (B strength ε : ℝ) (ψ : C(UnitTorus, ℝ))
    (S E : Set UnitTorus) (hSE : S ⊆ E) (ξ : RegionalNoiseSample E) : ℝ :=
  ∫ x : S, ψ x.1*(max (-B/ε^2) (min (B/ε^2) (coupling strength ε*ξ ⟨x.1,hSE x.2⟩))-
    coupling strength ε*ξ ⟨x.1,hSE x.2⟩) ∂Measure.comap Subtype.val volume

private theorem measurable_regionalInitialTruncationCell (B strength ε : ℝ)
    (ψ : C(UnitTorus, ℝ)) (S E : Set UnitTorus) (hS : MeasurableSet S) (hSE : S ⊆ E)
    [CompactSpace E] : Measurable (regionalInitialTruncationCell B strength ε ψ S E hSE) := by
  let ν : Measure S := Measure.comap Subtype.val volume
  haveI : IsFiniteMeasure ν := ⟨by
    change Measure.comap Subtype.val (volume : Measure UnitTorus) (univ : Set S) < ⊤
    rw [(MeasurableEmbedding.subtype_coe hS).comap_apply]
    exact measure_lt_top _ _⟩
  have hIncl : Continuous (fun x : S ↦ (⟨x.1,hSE x.2⟩ : E)) := continuous_subtype_val.subtype_mk _
  have hPr : Continuous (fun p : RegionalNoiseSample E × S ↦ (p.1, (⟨p.2.1,hSE p.2.2⟩ : E))) :=
    continuous_fst.prodMk (hIncl.comp continuous_snd)
  have hEval : Continuous (fun p : RegionalNoiseSample E × E ↦ p.1 p.2) := continuous_eval
  have hξ : Measurable (fun p : RegionalNoiseSample E × S ↦ p.1 ⟨p.2.1,hSE p.2.2⟩) :=
    (hEval.comp hPr).measurable
  have hG : Measurable (fun p : RegionalNoiseSample E × S ↦
      coupling strength ε*p.1 ⟨p.2.1,hSE p.2.2⟩) := measurable_const.mul hξ
  have hΨ : Measurable (fun p : RegionalNoiseSample E × S ↦ ψ p.2.1) :=
    ψ.continuous.measurable.comp (measurable_subtype_coe.comp measurable_snd)
  have hF : Measurable (fun p : RegionalNoiseSample E × S ↦ ψ p.2.1 *
      (max (-B/ε^2) (min (B/ε^2) (coupling strength ε*p.1 ⟨p.2.1,hSE p.2.2⟩))-
        coupling strength ε*p.1 ⟨p.2.1,hSE p.2.2⟩)) :=
    hΨ.mul ((measurable_const.max (measurable_const.min hG)).sub hG)
  exact (hF.stronglyMeasurable.integral_prod_right' (ν := ν)).measurable

private theorem regionalInitialTruncationCell_eq (φ : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    (B strength ε : ℝ) (ψ : C(UnitTorus, ℝ)) (S E : Set UnitTorus)
    (hS : MeasurableSet S) (hSE : S ⊆ E) (ω : Ω) :
    regionalInitialTruncationCell B strength ε ψ S E hSE (φ.regionalSample W ε E ω) =
      physicalInitialTruncationCell φ W B strength ε ψ S ω := by
  unfold physicalInitialTruncationCell
  rw [← integral_subtype_comap hS]
  rfl

set_option maxHeartbeats 1300000 in
theorem iIndepFun_physicalInitialTruncationCells
    {I : Type*} [IsProbabilityMeasure P] (φ : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    (B strength : ℝ) {ε : ℝ} (hε : 0 < ε) (ψ : C(UnitTorus, ℝ))
    (S : I → Set UnitTorus) (hS : ∀ i, MeasurableSet (S i))
    (z : I → UnitTorus) (R : I → ℝ) (hR : ∀ i, 0 ≤ R i)
    (hSub : ∀ i, S i ⊆ Metric.closedBall (z i) (R i))
    (hDis : Pairwise fun i j ↦ Disjoint
      (Metric.closedBall (z i) (R i+ε*φ.radius)) (Metric.closedBall (z j) (R j+ε*φ.radius)))
    {n : ℕ} (L : ℝ) (q : Fin n → ScreeningRadius) :
    iIndepFun (fun i (p : Ω × (Fin n → UnitTorusCandidate)) ↦
      physicalInitialTruncationCell φ W B strength ε ψ (S i) p.1)
      (physicalScreeningProductLaw P L q) := by
  let E (i : I) := Metric.closedBall (z i) (R i)
  letI : ∀ i, CompactSpace (E i) := fun _ ↦
    isCompact_iff_compactSpace.mp Metric.isClosed_closedBall.isCompact
  let G (i : I) (p : RegionalNoiseSample (E i) × (Fin n → UnitTorusCandidate)) :=
    regionalInitialTruncationCell B strength ε ψ (S i) (E i) (hSub i) p.1
  have hG (i : I) : Measurable (G i) :=
    (measurable_regionalInitialTruncationCell B strength ε ψ (S i) (E i) (hS i) (hSub i)).comp
      measurable_fst
  have hi := iIndepFun_regionalScreeningInputs φ W hε z R hR hDis L q
    (fun _ _ ↦ ∅) (fun _ _ ↦ MeasurableSet.empty) (fun _ _ _ _ ↦ by simp)
  have he (i : I) : (G i ∘ fun p : Ω × (Fin n → UnitTorusCandidate) ↦
      (φ.regionalSample W ε (E i) p.1, fun k ↦ restrictCandidates ((∅ : Set UnitTorus) ×ˢ univ)
        (p.2 k))) = fun p ↦ physicalInitialTruncationCell φ W B strength ε ψ (S i) p.1 := by
    funext p
    exact regionalInitialTruncationCell_eq φ W B strength ε ψ (S i) (E i) (hS i) (hSub i) p.1
  have hFam : (fun i (p : Ω × (Fin n → UnitTorusCandidate)) ↦
      G i (φ.regionalSample W ε (E i) p.1, fun k ↦ restrictCandidates ((∅ : Set UnitTorus) ×ˢ univ)
        (p.2 k))) = fun i p ↦ physicalInitialTruncationCell φ W B strength ε ψ (S i) p.1 :=
    funext he
  rw [← hFam]
  exact hi.comp G hG

theorem exists_iIndepFun_physicalInitialTruncationCells_colour
    {N n : ℕ} (hN₀ : 0 < N) (b : ℕ) [IsProbabilityMeasure P]
    (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    (B strength : ℝ) {ε : ℝ} (hε : 0 < ε) (ψ : C(UnitTorus, ℝ))
    (hColour : 2*(1/(2*(N : ℝ))+ε*φ.radius) ≤ (b : ℝ)/(N : ℝ))
    (L : ℝ) (q : Fin n → ScreeningRadius) :
    ∃ colour : (Fin 4 → Fin N) → Fin ((2*b+1)^4), ∀ j,
      iIndepFun (fun u : {u // colour u = j} ↦ fun p : Ω × (Fin n → UnitTorusCandidate) ↦
        physicalInitialTruncationCell φ W B strength ε ψ (unitCoarseGridSource N u.1) p.1)
        (physicalScreeningProductLaw P L q) := by
  obtain ⟨colour,hSep⟩ := exists_unitScreeningGrid_colouring hN₀ b
  refine ⟨colour,?_⟩
  intro j
  let I := {u // colour u = j}
  let z (u : I) := unitCoarseGridCentre N u.1
  let R : ℝ := 1/(2*(N : ℝ))
  have hSep' (u v : I) (hn : u ≠ v) : (b : ℝ)/(N : ℝ) < dist (z u) (z v) := by
    dsimp only [z]
    rw [dist_unitCoarseGridCentre_eq_screeningGridCentre hN₀]
    exact hSep u.1 v.1 (fun h ↦ hn (Subtype.ext h)) (u.2.trans v.2.symm)
  have hDis : Pairwise fun u v : I ↦ Disjoint
      (Metric.closedBall (z u) (R+ε*φ.radius)) (Metric.closedBall (z v) (R+ε*φ.radius)) := by
    intro u v huv
    refine disjoint_left.2 fun p hp hq ↦ ?_
    have h₁ := Metric.mem_closedBall.1 hp
    have h₂ := Metric.mem_closedBall.1 hq
    have h := dist_triangle (z u) p (z v)
    rw [dist_comm (z u) p] at h
    linarith only [h,h₁,h₂,(show 2*(R+ε*φ.radius) ≤ _ from hColour),hSep' u v huv]
  apply iIndepFun_physicalInitialTruncationCells φ W B strength hε ψ
    (fun u : I ↦ unitCoarseGridSource N u.1) (fun u ↦ measurableSet_unitCoarseGridSource _ _)
    z (fun _ ↦ R) (fun _ ↦ by dsimp only [R]; positivity) _ hDis L q
  intro u
  have hEq : 1/(N : ℝ)/2 = R := by dsimp only [R]; ring
  simpa only [z,hEq] using (unitCoarseGridSource_subset_ball hN₀ u.1)

end FixedMass
