import FixedMass.PhysicalMarkedWindowExclusions
import FixedMass.RareRayleighVaryingSelection

/-! One subsequence carries the Gaussian profile, the normalized rare
Rayleigh tests, all inverse limits, and the actual marked cell covers. -/

open Filter Function MeasureTheory Metric PAM4D ProbabilityTheory Set TopologicalSpace
open scoped BigOperators ENNReal InnerProductSpace FixedMass Topology

noncomputable section
namespace FixedMass

local instance rareMarkedGeometricSelectionUnitFact : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 6200000 in
set_option maxRecDepth 3500 in
theorem exists_physicalMarkedRare_joint_selection
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    {m B c a δ d D strength I v : ℝ} (hm : 0 < m)
    (hB : 16 ≤ B) (hc : 0 < c) (ha : 1 < a) (hδ : 0 < δ) (hd : 0 < d) (hD : 0 ≤ D)
    (hI : 0 ≤ I) (hv : 0 ≤ v) (scales : RareRayleighScales)
    (L ε R r counterterm : ℕ → ℝ) (hL : Tendsto L atTop atTop)
    (hε : ∀ n, 0 < ε n) (hr : ∀ n, 0 < r n)
    (i : ℕ → ∀ n, Fin (screeningCount (c*ε n) a (R n)))
    (η : ℕ → ℝ) (hη : ∀ j, 0 < η j)
    (hGeo : ∀ᶠ n in atTop, c*ε n ≤ R n ∧ R n ≤ 2 ∧ B*R n ≤ 8) :
    let Ωs (n : ℕ) := Ω × (Fin (screeningCount (c*ε n) a (R n)) → UnitTorusCandidate)
    ∀ (Useq : ∀ j n, ScreeningPotentialSection (Ωs n))
      (E : ∀ n, Set (Ωs n)) (Bad : ℕ → ∀ n, Set (Ωs n))
      (X : ∀ n, Ωs n → ℕ → ℝ) (f : ℕ → EuclideanRealL2) (u : ∀ n, Ωs n → EuclideanRealL2),
    let q (n : ℕ) := geometricScreeningSteps (mul_pos hc (hε n)) ha (rFinal := R n) B δ
    let Q (j n : ℕ) := q n (i j n)
    let uStep (j n : ℕ) := physicalStagePrefix (q n) (i j n)
    let U (n : ℕ) := clampedScreeningInitial hD strength (ε n) (counterterm n) (φ.sample W (ε n))
      (φ.measurable_sample W (ε n))
    let μ₀ (j n : ℕ) := physicalScreeningProductLaw P (L n) (uStep j n ∘ Fin.castSucc)
    let U₀ (j n : ℕ) := physicalScreeningOnProduct m hm (U n) (uStep j n ∘ Fin.castSucc)
    let μ (n : ℕ) := physicalScreeningProductLaw P (L n) (q n)
    let w (j n : ℕ) (p : Ωs n) := screeningLastView (screeningPrefixView (i j n).isLt p)
    let energy (j n : ℕ) (p : Ωs n) :=
      screeningEnergy m hm (Q j n) (U₀ j n) (w j n p).1
    let centers (j M n : ℕ) (p : Ωs n) :=
      rareLiftedActiveCenters δ (fun z => ((w j n p).2.2 z).1) (fun z => ((w j n p).2.2 z).2)
        (energy j n p) (fun z => rareCandidateLift (r n) (((w j n p).2.2 z).1)) ∩ closedBall 0 (M:ℝ)
    let Jstep (j n : ℕ) (p : Ωs n) := physicalScreeningLastJump m hm (U n) (uStep j n)
      (screeningPrefixView (i j n).isLt p)
    (∀ j, Tendsto (fun n => (Q j n).radius/r n) atTop (𝓝 (η j))) →
    (∀ j, ∀ᶠ n in atTop,
      μ₀ j n {p | screeningEnergy m hm (Q j n) (U₀ j n) p 0 < 5*(Q j n).delta} ≤
        ENNReal.ofReal (Real.exp (-(d*L n)))) →
    (∀ b > I, ∀ᶠ n in atTop, ENNReal.ofReal (Real.exp (-b*L n)) ≤ μ n (E n)) →
    (∀ k, ∃ b > I, ∀ᶠ n in atTop, μ n (Bad k n) ≤ ENNReal.ofReal (Real.exp (-b*L n))) →
    (∀ j n, ∀ᵐ p ∂(μ n), physicalScreeningGapAt m hm (Real.sqrt_pos.mpr (scales.hτ₀ j n)) δ
      ((Useq j n).operator p)) →
    (∀ n p, p ∈ E n → ‖u n p‖ = 1) →
    (∀ (s : Finset ℕ) (z : s → ℚ) n t,
      Integrable (fun p => Real.exp ((t*L n)*∑ k : s, (z k : ℝ)*X n p k)) (μ n)) →
    (∀ (s : Finset ℕ) (z : s → ℚ) (t e : ℝ), 0 < e → ∀ᶠ n in atTop,
      mgf (fun p => ∑ k : s, (z k : ℝ)*X n p k) (μ n) (t*L n) ≤
        Real.exp ((t^2*(v*‖∑ k : s, (z k : ℝ) • f k‖^2)/2+e)*L n)) →
    ∃ (K : ℕ) (θ : ℕ → ℕ) (p : ∀ n, Ωs (θ n)) (h e : EuclideanRealL2)
      (T S : ℕ → EuclideanRealL2 →L[ℝ] EuclideanRealL2) (hθ : StrictMono θ),
      (∀ n, p n ∈ E (θ n)) ∧ ‖h‖ ≤ Real.sqrt (2*I*v) ∧ ‖e‖ ≤ 1 ∧
      (∀ k, Tendsto (fun n => X (θ n) (p n) k) atTop (𝓝 ⟪f k,h⟫_ℝ)) ∧
      (∀ k, Tendsto (fun n => ⟪k,u (θ n) (p n)⟫_ℝ) atTop (𝓝 ⟪k,e⟫_ℝ)) ∧
      (∀ k, ∀ᶠ n in atTop, p n ∉ Bad k (θ n)) ∧
      (∀ j n, physicalScreeningGapAt m hm (Real.sqrt_pos.mpr (scales.hτ₀ j (θ n))) δ
        ((Useq j (θ n)).operator (p n))) ∧
      (∀ j M, 0 ≤ M → ∀ᶠ n in atTop, ∃ F : Finset UnitTorus, F.card ≤ K ∧
        ∀ x ∈ closedBall (0:UnitTorus) (r (θ n)*M), Jstep j (θ n) (p n) x ≠ 0 →
          ∃ z ∈ F, x ∈ closedBall z ((Q j (θ n)).radius/2)) ∧
      (∀ j M : ℕ, ∀ᶠ n in atTop, (w j (θ n) (p n)).2 ∉
        hasLocalUncoveredCandidatePoint (Q j (θ n)) 0 (r (θ n)*(M:ℝ))) ∧
      (∀ j M : ℕ, (∀ᶠ n in atTop, centers j M (θ n) (p n) = ∅) ∨
        ∃ (C : ℕ → NonemptyCompacts (Coordinates 4)) (Z : NonemptyCompacts (Coordinates 4)),
          (∀ᶠ n in atTop, (C n : Set (Coordinates 4)) = centers j M (θ n) (p n)) ∧
          Tendsto (fun n => hausdorffDist (C n : Set (Coordinates 4)) Z) atTop (𝓝 0)) ∧
      ∀ j,
        let R' := (scales.subsequence θ hθ).centeredInverse hm (fun j n => (Useq j (θ n)).operator (p n)) j
        (∀ x y, Tendsto (fun n => ⟪x,R' n y⟫_ℝ) atTop (𝓝 ⟪x,T j y⟫_ℝ)) ∧
        (∀ x y, Tendsto (fun n => ⟪x,(R' n*R' n) y⟫_ℝ) atTop (𝓝 ⟪x,S j y⟫_ℝ)) := by
  intro Ωs Useq E Bad X f u q Q uStep U μ₀ U₀ μ w energy centers Jstep hRel hRare hE hBad hGap hU hInt hMgf
  let J := I+1
  have hJ : I < J := lt_add_of_pos_right _ zero_lt_one
  obtain ⟨K,BadCell,BadHole,_,hProb,hCells,hHoles⟩ :=
    exists_geometricRareMarked_window_exclusions φ W hm hB hc ha hδ hd (lt_of_le_of_lt hI hJ) hD
      L ε R r counterterm hL hε hr i 0 η hη hGeo hRel hRare
  let BadAll (k n : ℕ) :=
    if k%3=0 then Bad (k/3) n else if k%3=1 then BadCell (k/3) n else BadHole (k/3) n
  have hBadAll (k : ℕ) : ∃ b > I, ∀ᶠ n in atTop, μ n (BadAll k n) ≤ ENNReal.ofReal (Real.exp (-b*L n)) := by
    by_cases h₀ : k%3=0
    · simpa only [BadAll,if_pos h₀] using hBad (k/3)
    by_cases h₁ : k%3=1
    · exact ⟨J,hJ,(hProb (k/3)).mono fun n hn => by simpa only [BadAll,if_neg h₀,if_pos h₁,neg_mul] using hn.1⟩
    · exact ⟨J,hJ,(hProb (k/3)).mono fun n hn => by simpa only [BadAll,if_neg h₀,if_neg h₁,neg_mul] using hn.2⟩
  let A (j n : ℕ) (p : Ωs n) := (Useq j n).operator p
  let G (n : ℕ) : Set (Ωs n) := {p | ∀ j, physicalScreeningGapAt m hm
    (Real.sqrt_pos.mpr (scales.hτ₀ j n)) δ (A j n p)}
  let E' (n : ℕ) := E n ∩ G n
  have hConull (n : ℕ) : ∀ᵐ p ∂(μ n), p ∈ G n := by
    change ∀ᵐ p ∂(μ n), ∀ j, physicalScreeningGapAt m hm (Real.sqrt_pos.mpr (scales.hτ₀ j n)) δ (A j n p)
    rw [ae_all_iff]
    exact fun j => hGap j n
  have hE' (b : ℝ) (hb : I < b) : ∀ᶠ n in atTop, ENNReal.ofReal (Real.exp (-b*L n)) ≤ μ n (E' n) :=
    (hE b hb).mono fun n hn => hn.trans_eq (measure_inter_conull (hConull n)).symm
  have hSymm (j n : ℕ) (p : Ωs n) (_hp : p ∈ E' n) (x y : UnitTorusL2) :
      ⟪A j n p x,y⟫_ℂ = ⟪x,A j n p y⟫_ℂ := (Useq j n).operator_inner_symmetric p x y
  have hG (j n : ℕ) (p : Ωs n) (hp : p ∈ E' n) (x : UnitTorusDomain) :
      (δ/scales.τ j n)*‖(x : UnitTorusL2)‖^2 ≤
        (⟪(x : UnitTorusL2),screenedOperator m (scales.τ j n) hm (scales.hτ₀ j n) (A j n p) x⟫_ℂ).re := by
    simpa only [physicalScreeningGapAt,Real.sq_sqrt (scales.hτ₀ j n).le] using hp.2 j x
  letI (n : ℕ) : IsProbabilityMeasure (μ n) := inferInstanceAs (IsProbabilityMeasure (physicalScreeningProductLaw P (L n) (q n)))
  obtain ⟨θ,p,h,e,T,S,hθ,hSel,hh,hX,hBad',he,hWeak,hCenters,hInv⟩ :=
    exists_rareRayleigh_varying_joint_selection μ L hL hI hv E' BadAll hE' hBadAll X f hInt hMgf
      u (fun n x hx => hU n x hx.1) (fun j n p => (w j n p).2.1) r δ
      (fun j n p z => ((w j n p).2.2 z).1) (fun j n p z => ((w j n p).2.2 z).2) energy
      scales hm hδ A hSymm hG
  refine ⟨K,θ,p,h,e,T,S,hθ,fun n => (hSel n).1,hh,he,hX,hWeak,?_,fun j n => (hSel n).2 j,?_,?_,?_,?_⟩
  · intro k
    have hIdx (n : ℕ) : BadAll (3*k) n = Bad k n := by
      simp only [BadAll,show (3*k)%3=0 by omega,if_pos,show (3*k)/3=k by omega]
    exact (hBad' (3*k)).mono fun n hn => (hIdx (θ n)) ▸ hn
  · intro j M hM
    obtain ⟨N,hN⟩ := exists_nat_gt M
    let k := Nat.pair j N
    have hIdx (n : ℕ) : BadAll (3*k+1) n = BadCell k n := by
      dsimp only [BadAll]
      rw [if_neg (show (3*k+1)%3≠0 by omega),if_pos (show (3*k+1)%3=1 by omega),
        show (3*k+1)/3=k by omega]
    filter_upwards [hθ.tendsto_atTop.eventually (hCells j N),hBad' (3*k+1)] with n hn hn'
    obtain ⟨F,hF,hCover⟩ := hn (p n) (hIdx (θ n) ▸ hn')
    exact ⟨F,hF,fun x hx hV => hCover x (closedBall_subset_closedBall
      ((mul_le_mul_of_nonneg_left hN.le (hr (θ n)).le).trans_eq (mul_comm _ _)) hx) hV⟩
  · intro j M
    let k := Nat.pair j M
    have hIdx (n : ℕ) : BadAll (3*k+2) n = BadHole k n := by
      dsimp only [BadAll]
      rw [if_neg (show (3*k+2)%3≠0 by omega),if_neg (show (3*k+2)%3≠1 by omega),
        show (3*k+2)/3=k by omega]
    refine (hBad' (3*k+2)).mono fun n hn => ?_
    exact hHoles j M (θ n) (p n) (hIdx (θ n) ▸ hn)
  · intro j M
    rcases hCenters j M with hEmpty | ⟨C,Z,hC,_,hZ⟩
    · exact .inl hEmpty
    · exact .inr ⟨C,Z,hC,hZ⟩
  · intro j
    exact (hInv j).2.2

end FixedMass
