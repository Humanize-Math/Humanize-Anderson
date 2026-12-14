import FixedMass.PhysicalMarkedMixedRemainderParts
import FixedMass.PhysicalMarkedMixedUpwardBound
import FixedMass.PhysicalMarkedMixedOtherBinary
import FixedMass.PhysicalMarkedMixedLeadingBound

/-! Current-radius bound for the actual mixed generator after both
leading marked tree attachments have been removed. -/

open Function MeasureTheory PAM4D Set
open scoped FixedMass ENNReal Classical

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
local instance (priority := 2000) markedMixedRemainderBoundFinDecEq : DecidableEq (Fin 2) := Classical.decEq _

set_option maxHeartbeats 4200000 in
theorem exists_physicalMarkedMixedRemainder_sameHeat_norm_le {α : ℝ}
    (hα : 0 < α) (hα' : α ≤ 1/4) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      {m r₀ s M : ℝ} (hr₀ : 0 < r₀), 0 ≤ m → 0 ≤ M →
      ∀ (V J : Ω → UnitTorusOperator),
      let r := r₀*Real.exp s
      let τ := cutoffTime r₀ s
      let t := α*τ
      let ht := mul_pos hα (cutoffTime_pos hr₀ s)
      let e := torusOperatorMode 1 (0:Grid 4)
      let j := ∫ ω,kernelPair (J ω) e e ∂P
      let b := physicalArityFullMass P ht V 2
      let Y := ENNReal.ofReal (scaledCumulantNorm 0 r (removeCumulantDiagonal t
        (physicalRelativeCumulant P ht (fun _ : Fin 1 => J) physicalMeanEndpointOrder)))
      let Z := ENNReal.ofReal (ordinaryCumulantNorm 2 r (removeCumulantDiagonal t
        (physicalRelativeCumulant P ht (fun _ : Fin 2 => V) coarseCovarianceOrder)))
      let q := physicalArityProfile P ht V r 8
      let Mq := physicalMarkedArityProfile P ht V J r 8
      r ≤ 1 →
      (∀ f, Measurable (fun ω => V ω f)) → (∀ f, Measurable (fun ω => J ω f)) →
      (∀ ω, ‖V ω‖ ≤ M) → (∀ ω, ‖J ω‖ ≤ M) →
      (∀ {I : Type} [Fintype I] (a : UnitTorus) (x : I × Bool → UnitTorus),
        physicalHeatCumulant P ht (fun _ : I => V) ((a+·) ∘ x) = physicalHeatCumulant P ht (fun _ : I => V) x) →
      (∀ {I : Type} [Fintype I] (a : UnitTorus) (x : I × Bool → UnitTorus),
        physicalHeatCumulant P ht (fun _ : I => J) ((a+·) ∘ x) = physicalHeatCumulant P ht (fun _ : I => J) x) →
      (∀ {I : Type} [Fintype I] (j : I) (a : UnitTorus) (x : I × Bool → UnitTorus),
        physicalHeatCumulant P ht (physicalOneMarkedSlots V J j) ((a+·) ∘ x) =
          physicalHeatCumulant P ht (physicalOneMarkedSlots V J j) x) →
      (∀ a (z : UnitTorus × UnitTorus),
        (∫ ω,physicalHeatSmoothedKernel ht (J ω) (a+z.1,a+z.2) ∂P) =
          ∫ ω,physicalHeatSmoothedKernel ht (J ω) z ∂P) →
      ENNReal.ofReal (scaledCumulantNorm (-2) r
        (physicalMarkedMixedGeneratorRemainderAtHeat (m := m) P ht V J (cutoffHeatLog m hr₀ s) τ b j)) ≤
        ENNReal.ofReal C*(Mq 3+q 1*Mq 2+q 2*Y+ENNReal.ofReal ‖j‖*Z) := by
  obtain ⟨CUp,hCUp,hUp⟩ := exists_physicalMarkedMixedUpward_three_norms_le hα hα'
  obtain ⟨CE,hCE,hE⟩ := exists_physicalMarkedMixedOtherBinary_empty_le hα hα'
  obtain ⟨CF,hCF,hF⟩ := exists_physicalMarkedMixedOtherBinary_full_le hα hα'
  obtain ⟨CL,hCL,hL⟩ := exists_physicalMarkedMixedLeading_left_norm_le hα hα'
  obtain ⟨CR,hCR,hR⟩ := exists_physicalMarkedMixedLeading_right_norm_le hα hα'
  let C₀ := max CUp (max CE (max CF (max CL CR)))
  have hC₀ : 0 ≤ C₀ := hCUp.trans (le_max_left _ _)
  refine ⟨9*C₀,by positivity,?_⟩
  intro Ω _ P _ m r₀ s M hr₀ hm hM V J r τ t ht e j b Y Z q Mq hr₁ hV hJ hVb hJb hStaV hStaJ hStaM hStaJ'
  have hr : 0 < r := mul_pos hr₀ (Real.exp_pos _)
  have hτ : τ = r^2 := by
    dsimp only [τ,cutoffTime,r]
    rw [mul_pow,← Real.exp_nat_mul]
    simp only [Nat.cast_ofNat]
  let t₀ := α*r^2
  let ht₀ := mul_pos hα (sq_pos_of_pos hr)
  let K := physicalResidualConnector m α (r^2)
  have htt : t=t₀ := congrArg (α*·) hτ
  have hT {I : Type} [Fintype I] (U : I → Ω → UnitTorusOperator) :
      physicalHeatCumulant P ht₀ U = physicalHeatCumulant P ht U :=
    physicalHeatCumulant_eq_of_time_eq P ht₀ ht htt.symm U
  have hStaV' {I : Type} [Fintype I] (a : UnitTorus) (x : I × Bool → UnitTorus) :
      physicalHeatCumulant P ht₀ (fun _ : I => V) ((a+·) ∘ x) = physicalHeatCumulant P ht₀ (fun _ : I => V) x := by
    rw [hT]
    exact hStaV a x
  have hStaJ₀ {I : Type} [Fintype I] (a : UnitTorus) (x : I × Bool → UnitTorus) :
      physicalHeatCumulant P ht₀ (fun _ : I => J) ((a+·) ∘ x) = physicalHeatCumulant P ht₀ (fun _ : I => J) x := by
    rw [hT]
    exact hStaJ a x
  have hStaM' {I : Type} [Fintype I] (i : I) (a : UnitTorus) (x : I × Bool → UnitTorus) :
      physicalHeatCumulant P ht₀ (physicalOneMarkedSlots V J i) ((a+·) ∘ x) =
        physicalHeatCumulant P ht₀ (physicalOneMarkedSlots V J i) x := by
    rw [hT]
    exact hStaM i a x
  have hStaJ₁ (a : UnitTorus) (z : UnitTorus × UnitTorus) :
      (∫ ω,physicalHeatSmoothedKernel ht₀ (J ω) (a+z.1,a+z.2) ∂P) =
        ∫ ω,physicalHeatSmoothedKernel ht₀ (J ω) z ∂P := by
    have hTime {u v : ℝ} (hu : 0 < u) (hv : 0 < v) (he : u=v) (A : UnitTorusOperator) :
        physicalHeatSmoothedKernel hu A = physicalHeatSmoothedKernel hv A := by
      subst v
      rfl
    have hK (ω : Ω) := hTime ht₀ ht htt.symm (J ω)
    simp only [hK]
    exact hStaJ' a z
  let U : Fin 2 → Ω → UnitTorusOperator := ![J,V]
  have hU₀ {q : Fin 2} (hq : q ∈ hierarchyRemaining (0:Fin 2)) : U q = V := by
    rcases markedMixedSlot_eq_zero_or_one q with h | h
    · exact ((Finset.mem_erase.mp hq).1 h).elim
    · rw [h]
      rfl
  have hU₁ {q : Fin 2} (hq : q ∈ hierarchyRemaining (1:Fin 2)) : q=0 := by
    rcases markedMixedSlot_eq_zero_or_one q with h | h
    · exact h
    · exact ((Finset.mem_erase.mp hq).1 h).elim
  let k₀ : {k : Fin 2 // k ∈ hierarchyRemaining (1:Fin 2) \ (markedMixedEmptySplit 1).1} :=
    ⟨0,Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨by norm_num,Finset.mem_univ _⟩,Finset.not_mem_empty _⟩⟩
  let k₁ : {k : Fin 2 // k ∈ (markedMixedFullSplit 1).1} :=
    ⟨0,Finset.mem_erase.mpr ⟨by norm_num,Finset.mem_univ _⟩⟩
  have hAE : physicalMixedBinarySlots (fun q : {k : Fin 2 // k ∈ hierarchyRemaining (0:Fin 2) \
      (markedMixedEmptySplit 0).1} => U q.1) J = physicalOneMarkedSlots V J none := by
    funext j
    cases j with
    | none => simp [physicalMixedBinarySlots,physicalOneMarkedSlots]
    | some j => simp [physicalMixedBinarySlots,physicalOneMarkedSlots,hU₀ (Finset.mem_sdiff.mp j.2).1]
  have hAF : physicalMixedBinarySlots (fun q : {k : Fin 2 // k ∈ (markedMixedFullSplit 0).1} => U q.1) J =
      physicalOneMarkedSlots V J none := by
    funext j
    cases j with
    | none => simp [physicalMixedBinarySlots,physicalOneMarkedSlots]
    | some j => simp [physicalMixedBinarySlots,physicalOneMarkedSlots,hU₀ j.2]
  have hBE : physicalMixedBinarySlots (fun q : {k : Fin 2 // k ∈ hierarchyRemaining (1:Fin 2) \
      (markedMixedEmptySplit 1).1} => U q.1) V = physicalOneMarkedSlots V J (some k₀) := by
    funext j
    cases j with
    | none => simp [physicalMixedBinarySlots,physicalOneMarkedSlots]
    | some j =>
      have h : j=k₀ := Subtype.ext (hU₁ (Finset.mem_sdiff.mp j.2).1)
      rw [h]
      simp [physicalMixedBinarySlots,physicalOneMarkedSlots,k₀,U]
  have hBF : physicalMixedBinarySlots (fun q : {k : Fin 2 // k ∈ (markedMixedFullSplit 1).1} => U q.1) V =
      physicalOneMarkedSlots V J (some k₁) := by
    funext j
    cases j with
    | none => simp [physicalMixedBinarySlots,physicalOneMarkedSlots]
    | some j =>
      have h : j=k₁ := Subtype.ext (hU₁ j.2)
      rw [h]
      simp [physicalMixedBinarySlots,physicalOneMarkedSlots,k₁,U]
  obtain ⟨hUp₀,hUp₁,hUp₂⟩ := hUp P hm hr hr₁ hM V J hV hJ hVb hJb hStaM'
  have hE₀ := hE P hm hr hr₁ hM V J J 0 none hV hJ hJ hVb hJb hJb hAE hStaV' hStaM'
  have hF₀ := hF P hm hr hr₁ hM V J J 0 none hV hJ hJ hVb hJb hJb hAF hStaV' hStaM'
  have hE₁ := hE P hm hr hr₁ hM V J V 1 (some k₀) hV hJ hV hVb hJb hVb hBE hStaV' hStaM'
  have hF₁ := hF P hm hr hr₁ hM V J V 1 (some k₁) hV hJ hV hVb hJb hVb hBF hStaV' hStaM'
  have hL₀ := hL P hm hr hr₁ hM V J hV hJ hVb hJb hStaV' hStaJ₀ hStaJ₁
  have hR₀ := hR P hm hr hr₁ hM V J hV hJ hVb hJb hStaV' hStaJ₀ hStaJ₁
  let b₀ := physicalArityFullMass P ht₀ V 2
  let Y₀ := ENNReal.ofReal (scaledCumulantNorm 0 r (removeCumulantDiagonal t₀
    (physicalRelativeCumulant P ht₀ (fun _ : Fin 1 => J) physicalMeanEndpointOrder)))
  let Z₀ := ENNReal.ofReal (ordinaryCumulantNorm 2 r (removeCumulantDiagonal t₀
    (physicalRelativeCumulant P ht₀ (fun _ : Fin 2 => V) coarseCovarianceOrder)))
  let q₀ := physicalArityProfile P ht₀ V r 8
  let M₀ := physicalMarkedArityProfile P ht₀ V J r 8
  let T := M₀ 3+q₀ 1*M₀ 2+q₀ 2*Y₀+ENNReal.ofReal ‖j‖*Z₀
  let F (i : Fin 9) (x : Fin 3 → UnitTorus) := physicalMarkedMixedRemainderParts (m := m) P ht₀ V J b₀ j x i
  have hC (D : ℝ) (hD : D ≤ C₀) {u v : ℝ≥0∞}
      (hu : u ≤ ENNReal.ofReal D*v) (hv : v ≤ T) : u ≤ ENNReal.ofReal C₀*T :=
    hu.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal hD) hv)
  have htUp : M₀ 3 ≤ T := by dsimp only [T]; exact le_self_add.trans (le_self_add.trans le_self_add)
  have htOther : q₀ 1*M₀ 2 ≤ T := by dsimp only [T]; exact le_add_self.trans (le_self_add.trans le_self_add)
  have htLead : q₀ 2*Y₀+ENNReal.ofReal ‖j‖*Z₀ ≤ T := by dsimp only [T]; rw [add_assoc]; exact le_add_self
  have hBudget (i : Fin 9) : ENNReal.ofReal (scaledCumulantNorm (-2) r (F i)) ≤ ENNReal.ofReal C₀*T := by
    fin_cases i
    · exact hC CUp (le_max_left _ _) hUp₀ htUp
    · exact hC CUp (le_max_left _ _) hUp₁ htUp
    · exact hC CUp (le_max_left _ _) hUp₂ htUp
    · exact hC CF ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))) hF₀ htOther
    · exact hC CE ((le_max_left _ _).trans (le_max_right _ _)) hE₀ htOther
    · exact hC CE ((le_max_left _ _).trans (le_max_right _ _)) hE₁ htOther
    · exact hC CF ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))) hF₁ htOther
    · exact hC CL ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))) hL₀ htLead
    · exact hC CR ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))) hR₀ htLead
  have hKC : Continuous K := continuous_const.mul (Complex.continuous_ofReal.comp
    (uvCompactTorusHeat4_continuous (smoothingResidualTime_pos (by linarith) (sq_pos_of_pos hr))))
  have hUpC (A B : Ω → UnitTorusOperator) (hA : ∀ f, Measurable (fun ω => A ω f))
      (hB : ∀ f, Measurable (fun ω => B ω f)) (hAb : ∀ ω, ‖A ω‖ ≤ M) (hBb : ∀ ω, ‖B ω‖ ≤ M)
      (i : Fin 2) : Continuous (physicalMarkedMixedUpwardAt P ht₀ V J A B K i) :=
    continuous_physicalMarkedMixedUpwardAt P ht₀ hM V J A B K hKC hV hJ hA hB hVb hJb hAb hBb i
  have hBinC (A B : Ω → UnitTorusOperator) (hA : ∀ f, Measurable (fun ω => A ω f))
      (hB : ∀ f, Measurable (fun ω => B ω f)) (hAb : ∀ ω, ‖A ω‖ ≤ M) (hBb : ∀ ω, ‖B ω‖ ≤ M)
      (i : Fin 2) (S : (hierarchyRemaining i).powerset) : Continuous (physicalMarkedMixedBinaryAt P ht₀ V J A B K i S) :=
    continuous_physicalMarkedMixedBinaryAt P ht₀ hM V J A B K hKC hV hJ hA hB hVb hJb hAb hBb i S
  have hCPart (i : Fin 9) : Continuous (F i) := by
    fin_cases i
    · exact hUpC J V hJ hV hJb hVb 0
    · exact hUpC V J hV hJ hVb hJb 0
    · exact hUpC V V hV hV hVb hVb 1
    · exact hBinC J V hJ hV hJb hVb 0 (markedMixedFullSplit 0)
    · exact hBinC V J hV hJ hVb hJb 0 (markedMixedEmptySplit 0)
    · exact hBinC V V hV hV hVb hVb 1 (markedMixedEmptySplit 1)
    · exact hBinC V V hV hV hVb hVb 1 (markedMixedFullSplit 1)
    · exact (hBinC J V hJ hV hJb hVb 0 physicalMarkedMixedLeftSplit).sub
        (continuous_physicalMarkedDiagonalAttachment hα (by linarith) (sq_pos_of_pos hr) b₀ j true false)
    · exact (hBinC V J hV hJ hVb hJb 0 physicalMarkedMixedRightSplit).sub
        (continuous_physicalMarkedDiagonalAttachment hα (by linarith) (sq_pos_of_pos hr) b₀ j true true)
  have hI (i : Fin 9) : Integrable (F i) := (hCPart i).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hSum := (ennreal_scaledCumulantNorm_finset_sum_le hr (-2) Finset.univ F (fun i _ => hI i)).trans
    (Finset.sum_le_sum (fun i _ => hBudget i))
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hSum
  have hEq : physicalMarkedMixedGeneratorRemainderAtHeat (m := m) P ht V J (cutoffHeatLog m hr₀ s) τ b j =
      (fun z => ∑ i : Fin 9,F i z) := by
    funext z
    refine (physicalMarkedMixedRemainder_sameHeat_eq_nine (m := m) P hr₀ hα (by linarith) s hM V J
      hV hJ hVb hJb b j z).trans ?_
    have htime {u v : ℝ} (hu : 0 < α*u) (hv : 0 < α*v) (he : u=v) :
        physicalMarkedMixedRemainderParts (m := m) P hu V J (physicalArityFullMass P hu V 2) j z =
          physicalMarkedMixedRemainderParts (m := m) P hv V J (physicalArityFullMass P hv V 2) j z := by
      subst v
      rfl
    simp only [F,b,b₀,htime ht ht₀ hτ]
  rw [hEq]
  have hT' : T = Mq 3+q 1*Mq 2+q 2*Y+ENNReal.ofReal ‖j‖*Z := by
    have hRel {I : Type} [Fintype I] {d : ℕ} (U : I → Ω → UnitTorusOperator)
        (e : I × Bool ≃ Fin (d+1)) :
        physicalRelativeCumulant P ht₀ U e = physicalRelativeCumulant P ht U e := by
      funext z
      unfold physicalRelativeCumulant
      rw [hT]
    dsimp only [T,M₀,Mq,q₀,q,Y₀,Y,Z₀,Z,b₀,b,physicalMarkedArityProfile,physicalArityProfile,
      physicalRelativeCumulant]
    simp only [hT,hRel,← htt]
  have hCoeff : ((9:ℕ):ℝ≥0∞)*ENNReal.ofReal C₀ = ENNReal.ofReal (9*C₀) := by
    rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 9)]
    norm_num
  rw [hT',← mul_assoc,hCoeff] at hSum
  exact hSum

end FixedMass
