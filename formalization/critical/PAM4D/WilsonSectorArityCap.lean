import PAM4D.WilsonSectorCovarianceRegularity
import PAM4D.WilsonSectorEndpointSourceNorm
import PAM4D.WilsonNormContinuity

/-!
# Complete retained mixed-sector arity cap on the closed Wilson clock
-/

open Function Filter MeasureTheory Finset Polynomial Set
open scoped BigOperators Classical ContinuousMap Polynomial Topology ENNReal

noncomputable section
namespace PAM4D

variable {Ω V : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {L : ℝ} [Fact (0 < L)]
local notation "T" => PAMTorus L

def wilsonSectorLogSampleVertex (u m : V → ℂ) (hu : ∀ i, ‖u i‖ = 1)
    (huRe : ∀ i, 0 < (u i).re) (hm : ∀ i, 0 < (m i*u i).re)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (ρ γ a : ℝ)
    (G Q : V → ℂ[X]) (M : ℕ) (A : Ω → C(T,ℂ)) (t : ℝ) (i : V) (n : ℕ) (x y : T) (ω : Ω) : ℂ :=
  let r := wilsonLogRadius ε t
  let hb : 0 < δ*r^2 := mul_pos hδ (sq_pos_of_pos (wilsonLogRadius_pos hε t))
  let K := wilsonSectorClosedGreen (hu i) (huRe i) (hm i) ε ρ γ a t
  uvBoundedComplexHeatConvolution L ((δ*r^2:ℝ):ℂ) hb
    ((finiteVertex (M+1) (uvBoundedPotential (A ω) (G i) (Q i)) (C K)).coeff n (uvArityRightHeatProfile4 hb y)) x

theorem wilsonSectorLogSampleVertex_eq_heat (u m : V → ℂ) (hu : ∀ i, ‖u i‖ = 1)
    (huRe : ∀ i, 0 < (u i).re) (hm : ∀ i, 0 < (m i*u i).re)
    {ε δ ρ γ a t : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (ht : t < wilsonSectorFullEnd ε ρ γ a)
    (G Q : V → ℂ[X]) (M : ℕ) (A : Ω → C(T,ℂ)) (i : V) (n : ℕ) (x y : T) (ω : Ω) :
    wilsonSectorLogSampleVertex u m hu huRe hm hε hδ ρ γ a G Q M A t i n x y ω =
      wilsonSmoothedVertexEndpoint (hu i) (huRe i) (m i) (G i) (Q i) M n
        (mul_pos hδ (sq_pos_of_pos (wilsonLogRadius_pos hε t))) (wilsonSectorHeatTime ε ρ γ a t) (A ω) x y := by
  unfold wilsonSectorLogSampleVertex wilsonSmoothedVertexEndpoint uvAngledTestedVertexPath
  simp only [wilsonSectorClosedGreen,if_pos ht]

def wilsonSectorLogArityCap (p : ℕ) (u m : V → ℂ) (hu : ∀ i, ‖u i‖ = 1)
    (huRe : ∀ i, 0 < (u i).re) (hm : ∀ i, 0 < (m i*u i).re)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (ρ γ a : ℝ)
    (G Q : V → ℂ[X]) (M : ℕ) (A : Ω → C(T,ℂ)) (k : ℕ) (t : ℝ) : ℝ≥0∞ :=
  wilsonFiniteArityNorm (P := P) (wilsonLogRadius ε t) p M
    (wilsonSectorLogSampleVertex u m hu huRe hm hε hδ ρ γ a G Q M A t) k

@[simp] theorem wilsonSectorLogArityCap_zero (p : ℕ) (u m : V → ℂ) (hu : ∀ i, ‖u i‖ = 1)
    (huRe : ∀ i, 0 < (u i).re) (hm : ∀ i, 0 < (m i*u i).re)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (ρ γ a : ℝ)
    (G Q : V → ℂ[X]) (M : ℕ) (A : Ω → C(T,ℂ)) (t : ℝ) :
    wilsonSectorLogArityCap (P := P) p u m hu huRe hm hε hδ ρ γ a G Q M A 0 t = 0 := by
  simp [wilsonSectorLogArityCap,wilsonFiniteArityNorm,wilsonSlotEndpointNorm,endpointAnchoredNorm]

private theorem continuousOn_terminal_eq {S : Type} [TopologicalSpace S] {b : ℝ} (hb : 0 < b)
    {F : ℝ → S → ℂ} (hF : ContinuousOn (fun q : ℝ × S ↦ F q.1 q.2) (Icc 0 b ×ˢ univ))
    (z w : S) (hEq : ∀ v < b, F v z = F v w) : F b z = F b w := by
  have hNear : ∀ᶠ v in 𝓝[<] b, v ∈ Icc 0 b := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Ioi_mem_nhds hb)] with v h₁ h₂
    exact ⟨le_of_lt (show 0 < v from h₂),(show v < b from h₁).le⟩
  have hLim (j : S) : Tendsto (fun v ↦ F v j) (𝓝[<] b) (𝓝 (F b j)) := by
    let g (v : ℝ) : ℝ × S := (v,j)
    have hg : Continuous g := continuous_id.prodMk continuous_const
    have hm : MapsTo g (Icc 0 b) (Icc 0 b ×ˢ univ) := fun _ hv ↦ ⟨hv,mem_univ _⟩
    have hC : ContinuousOn (fun v ↦ F v j) (Icc 0 b) := hF.comp hg.continuousOn hm
    exact (hC b ⟨hb.le,le_rfl⟩).tendsto.mono_left
      (le_inf nhdsWithin_le_nhds (le_principal_iff.mpr hNear))
  have hEventually : (fun v ↦ F v z) =ᶠ[𝓝[<] b] fun v ↦ F v w :=
    (show ∀ᶠ v in 𝓝[<] b, v < b from self_mem_nhdsWithin).mono hEq
  exact tendsto_nhds_unique_of_eventuallyEq (hLim z) (hLim w) hEventually

set_option maxHeartbeats 1800000 in
theorem wilsonSectorLogArityCap_real_regular [Fintype V] [Nonempty V] (p M k : ℕ)
    (root : Fin k) (hL : 1 ≤ L)
    (W : WhiteNoiseLaw (volume : Measure T) P) {φ : Coordinates 4 → ℝ}
    (hφ : Continuous φ) (hcφ : HasCompactSupport φ) {B : ℝ}
    (hφM : Measurable (torusRealMollifier L φ)) (hB : ∀ a, |torusRealMollifier L φ a| ≤ B)
    (ξ : T → Ω → ℝ) (hξ : Measurable (uncurry ξ))
    (hVer : ∀ x, ξ x =ᵐ[P] W.evaluate (mollifierNoiseTest hφM hB x))
    (A : Ω → C(T,ℂ)) (hA : ∀ᵐ ω ∂P, ∀ x, A ω x = (ξ x ω : ℂ)) (hAM : StronglyMeasurable A)
    (hMom : ∀ d : ℕ, Integrable (fun ω ↦ (1+‖A ω‖)^d) P)
    (u m : V → ℂ) (hu : ∀ i, ‖u i‖ = 1) (huRe : ∀ i, 0 < (u i).re)
    (hm : ∀ i, 0 < (m i*u i).re)
    {G Q : V → ℂ[X]} (hG : ∀ i, VanishesBelow 1 (G i)) (hQ : ∀ i, VanishesBelow 2 (Q i))
    {ε δ ρ γ a : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (hρ : 0 < ρ) (hγ : 0 < γ) (ha : 0 < a) (hερ : ε ≤ ρ) :
    let Y := wilsonSectorLogArityCap (P := P) p u m hu huRe hm hε hδ ρ γ a G Q M A k
    let U := Icc 0 (wilsonSectorFullEnd ε ρ γ a)
    ContinuousOn (fun v ↦ (Y v).toReal) U ∧ ∀ v ∈ U, Y v ≠ ⊤ := by
  intro Y U
  let T₀ := wilsonSectorFullEnd ε ρ γ a
  let r := wilsonLogRadius ε
  let X := wilsonSectorLogSampleVertex u m hu huRe hm hε hδ ρ γ a G Q M A
  have hr : Continuous r := continuous_const.mul Real.continuous_exp
  have hr₀ (s : ℝ) (_ : s ∈ U) : 0 < r s := wilsonLogRadius_pos hε s
  have hT₀ : 0 < T₀ := by
    have hShort : 0 ≤ wilsonShortEnd ε ρ :=
      Real.log_nonneg ((le_div_iff₀ hε).mpr (by simpa only [one_mul] using hερ))
    dsimp [T₀]
    rw [wilsonSectorFullEnd_eq ha]
    exact add_pos_of_nonneg_of_pos hShort (by positivity)
  let f (d : Fin k → V) (n : Fin k → Fin (M+1)) (v : ℝ) :=
    wilsonSlotEndpointFamily (P := P) (X v) d (fun i ↦ (n i : ℕ))
  have hC (d : Fin k → V) (n : Fin k → Fin (M+1)) :
      ContinuousOn (fun q : ℝ × (Fin k × Bool → T) ↦ f d n q.1 q.2) (U ×ˢ Set.univ) :=
    wilsonSectorLogEndpointDensity_continuousOn (u ∘ d) (m ∘ d) (fun i ↦ hu (d i)) (fun i ↦ huRe (d i))
      (fun i ↦ hm (d i)) hε hδ hρ hγ ha (G ∘ d) (Q ∘ d) (fun _ ↦ M) (fun i ↦ (n i : ℕ))
      (fun i ↦ Nat.lt_succ_iff.mp (n i).isLt) A hAM hMom
  have hS₀ (v : ℝ) (hv : v < T₀) (d : Fin k → V) (n : Fin k → Fin (M+1))
      (y : T) (z : Fin k × Bool → T) : f d n v (fun j ↦ y + z j) = f d n v z := by
    have hX (i : V) (j : ℕ) : X v i j = fun x y ω ↦
        wilsonSmoothedVertexEndpoint (hu i) (huRe i) (m i) (G i) (Q i) M j
          (mul_pos hδ (sq_pos_of_pos (wilsonLogRadius_pos hε v)))
          (wilsonSectorHeatTime ε ρ γ a v) (A ω) x y := by
      funext x y ω
      exact wilsonSectorLogSampleVertex_eq_heat u m hu huRe hm hε hδ hv G Q M A i j x y ω
    unfold f wilsonSlotEndpointFamily wilsonEndpointFamily X
    simp only [show ∀ i j, wilsonSectorLogSampleVertex u m hu huRe hm hε hδ ρ γ a G Q M A v i j = _ from hX]
    exact wilsonSectorStochasticEndpointPath_stationary hL W hφ hcφ hφM hB ξ hξ hVer A hA
      (u ∘ d) (m ∘ d) (fun i ↦ hu (d i)) (fun i ↦ huRe (d i))
      (mul_pos hδ (sq_pos_of_pos (wilsonLogRadius_pos hε v)))
      (fun i ↦ hG (d i)) (fun i ↦ hQ (d i)) (fun _ ↦ M) (fun i ↦ (n i:ℕ)) root
      (wilsonSectorHeatTime ε ρ γ a v) y z
  have hS (v : ℝ) (hv : v ∈ U) (d : Fin k → V) (n : Fin k → Fin (M+1))
      (y : T) (z : Fin k × Bool → T) : f d n v (fun j ↦ y+z j) = f d n v z := by
    rcases lt_or_eq_of_le hv.2 with hv' | hv'
    · exact hS₀ v hv' d n y z
    · subst v
      exact continuousOn_terminal_eq (F := f d n) hT₀ (hC d n) (fun j ↦ y+z j) z
        (fun v hv ↦ hS₀ v hv d n y z)
  exact wilsonFiniteArityNorm_real_continuousOn (P := P) hr.continuousOn hr₀ p M k root X hC hS

set_option maxHeartbeats 650000 in
theorem wilsonSectorLogArityCap_terminal_le [Fintype V] [Nonempty V] (p M k : ℕ) (root : Fin k)
    (hL : 1 ≤ L) (W : WhiteNoiseLaw (volume : Measure T) P) {φ : Coordinates 4 → ℝ}
    (hφ : Continuous φ) (hcφ : HasCompactSupport φ) {B : ℝ}
    (hφM : Measurable (torusRealMollifier L φ)) (hB : ∀ a, |torusRealMollifier L φ a| ≤ B)
    (ξ : T → Ω → ℝ) (hξ : Measurable (uncurry ξ))
    (hVer : ∀ x, ξ x =ᵐ[P] W.evaluate (mollifierNoiseTest hφM hB x))
    (A : Ω → C(T,ℂ)) (hA : ∀ᵐ ω ∂P, ∀ x, A ω x = (ξ x ω : ℂ)) (hAM : StronglyMeasurable A)
    (hMom : ∀ d : ℕ, Integrable (fun ω => (1+‖A ω‖)^d) P)
    (u m : V → ℂ) (hu : ∀ i, ‖u i‖ = 1) (huRe : ∀ i, 0 < (u i).re) (hm : ∀ i, 0 < (m i*u i).re)
    {G Q : V → ℂ[X]} (hG : ∀ i, VanishesBelow 1 (G i)) (hQ : ∀ i, VanishesBelow 2 (Q i))
    {ε δ ρ γ a : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (hρ : 0 < ρ) (hγ : 0 < γ) (ha : 0 < a) (hερ : ε ≤ ρ)
    {C : ℝ} (hC : 0 ≤ C) :
    let T₀ := wilsonSectorFullEnd ε ρ γ a
    let Y := wilsonSectorLogArityCap (P := P) p u m hu huRe hm hε hδ ρ γ a G Q M A k
    (∀ t ∈ Ico 0 T₀, Y t ≤ ENNReal.ofReal C) → Y T₀ ≤ ENNReal.ofReal C := by
  intro T₀ Y hY
  have hRegular := wilsonSectorLogArityCap_real_regular p M k root hL W hφ hcφ hφM hB ξ hξ hVer A hA hAM hMom
    u m hu huRe hm hG hQ hε hδ hρ hγ ha hερ
  have hT : 0 < T₀ := by
    dsimp only [T₀]
    rw [wilsonSectorFullEnd_eq ha]
    exact add_pos_of_nonneg_of_pos (Real.log_nonneg ((one_le_div hε).2 hερ)) (by positivity)
  have hIn : T₀ ∈ Icc 0 T₀ := ⟨hT.le,le_rfl⟩
  haveI : NeBot (𝓝[Ico 0 T₀] T₀) := mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Ico hT.ne]; exact hIn)
  have hLim : Tendsto (fun t => (Y t).toReal) (𝓝[Ico 0 T₀] T₀) (𝓝 ((Y T₀).toReal)) :=
    (hRegular.1 T₀ hIn).mono_left (nhdsWithin_mono _ Ico_subset_Icc_self)
  apply (ENNReal.le_ofReal_iff_toReal_le (hRegular.2 T₀ hIn) hC).mpr
  have hNear : ∀ᶠ t in 𝓝[Ico 0 T₀] T₀, t ∈ Ico 0 T₀ := self_mem_nhdsWithin
  exact le_of_tendsto hLim (hNear.mono fun t ht => ENNReal.toReal_le_of_le_ofReal hC (hY t ht))

set_option maxHeartbeats 850000 in
theorem wilsonSectorLogArityCap_bounds (p M : ℕ) (hL : 1 ≤ L)
    (W : WhiteNoiseLaw (volume : Measure T) P) {φ : Coordinates 4 → ℝ}
    (hφ : Continuous φ) (hcφ : HasCompactSupport φ) {B : ℝ}
    (hφM : Measurable (torusRealMollifier L φ)) (hB : ∀ a, |torusRealMollifier L φ a| ≤ B)
    (ξ : T → Ω → ℝ) (hξ : Measurable (uncurry ξ))
    (hVer : ∀ x, ξ x =ᵐ[P] W.evaluate (mollifierNoiseTest hφM hB x))
    (A : Ω → C(T,ℂ)) (hA : ∀ᵐ ω ∂P, ∀ x, A ω x = (ξ x ω : ℂ))
    (u m : V → ℂ) (hu : ∀ i, ‖u i‖ = 1) (huRe : ∀ i, 0 < (u i).re) (hm : ∀ i, 0 < (m i*u i).re)
    {G Q : V → ℂ[X]} (hG : ∀ i, VanishesBelow 1 (G i)) (hQ : ∀ i, VanishesBelow 2 (Q i))
    {ε δ ρ γ a t : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (ht : t < wilsonSectorFullEnd ε ρ γ a)
    {I : Type} [Fintype I] (root : I) (d : I → V) :
    let r := wilsonLogRadius ε t
    let X := wilsonSectorLogSampleVertex u m hu huRe hm hε hδ ρ γ a G Q M A t
    (∑ n ∈ wilsonRetainedSlotDegrees I M,
      wilsonSlotEndpointNorm (P := P) r p X d (fun v ↦ (n v : ℕ))) ≤
      wilsonSectorLogArityCap (P := P) p u m hu huRe hm hε hδ ρ γ a G Q M A (Fintype.card I) t := by
  intro r X
  apply wilsonFiniteArityNorm_bound root r p M X d
  intro d' n
  let e : (Fin (Fintype.card I) × Bool) → (Fin (Fintype.card I) × Bool) := id
  obtain ⟨hM,_,hS⟩ := wilsonSectorEndpointFamily_actual_regular (Fintype.equivFin I root) d' e
    hL W hφ hcφ hφM hB ξ hξ hVer A hA u m hu huRe
    (mul_pos hδ (sq_pos_of_pos (wilsonLogRadius_pos hε t))) (wilsonSectorHeatTime ε ρ γ a t)
    hG hQ (fun _ ↦ M) n
  simp only [e,Function.comp_id] at hM hS
  have hX (i : Fin (Fintype.card I)) : X (d' i) (n i) = fun x y ω ↦
      wilsonSmoothedVertexEndpoint (hu (d' i)) (huRe (d' i)) (m (d' i)) (G (d' i)) (Q (d' i)) M (n i)
        (mul_pos hδ (sq_pos_of_pos (wilsonLogRadius_pos hε t)))
        (wilsonSectorHeatTime ε ρ γ a t) (A ω) x y := by
    funext x y ω
    exact wilsonSectorLogSampleVertex_eq_heat u m hu huRe hm hε hδ ht G Q M A (d' i) (n i) x y ω
  unfold wilsonSlotEndpointFamily
  simp only [hX]
  exact ⟨hM,hS⟩

theorem wilsonSectorLogArityCap_bounds_finDegree {j : ℕ} (p M : ℕ)
    (u m : Fin j → ℂ) (hu : ∀ i, ‖u i‖ = 1) (huRe : ∀ i, 0 < (u i).re) (hm : ∀ i, 0 < (m i*u i).re)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (ρ γ a t : ℝ)
    (G Q : Fin j → ℂ[X]) (A : Ω → C(T,ℂ)) {n : Fin j → Fin (M+1)}
    (hn : n ∈ wilsonRetainedSlotDegrees (Fin j) M) {C : ℝ} (hC : 0 ≤ C)
    (hCap : wilsonSectorLogArityCap (P := P) p u m hu huRe hm hε hδ ρ γ a G Q M A j t ≤ ENNReal.ofReal C) :
    let r := wilsonLogRadius ε t
    let D := wilsonSectorLogEndpointDensity (P := P) u m hu huRe hm hε hδ ρ γ a G Q (fun _ => M) (fun i => (n i:ℕ)) A t
    endpointAnchoredNorm r p D ≤ ENNReal.ofReal (r ^ (2*(j:ℝ)-4)*C) := by
  intro r D
  let X := wilsonSectorLogSampleVertex u m hu huRe hm hε hδ ρ γ a G Q M A t
  have hBound : aritySpatialScale r j * endpointAnchoredNorm r p D ≤ ENNReal.ofReal C := by
    have h := (Finset.single_le_sum (f := fun z : Fin j → Fin (M+1) =>
      wilsonSlotEndpointNorm (P := P) r p X id (fun i => (z i : ℕ))) (fun _ _ => zero_le _) hn).trans
      ((le_iSup (fun d : Fin j → Fin j => ∑ z ∈ wilsonRetainedSlotDegrees (Fin j) M,
        wilsonSlotEndpointNorm (P := P) r p X d (fun i => (z i : ℕ))) id).trans hCap)
    simpa only [wilsonSlotEndpointNorm,Fintype.card_fin] using h
  have hr : 0 < r := wilsonLogRadius_pos hε t
  let x := r ^ (4-2*(j:ℝ))
  have hx : 0 < x := Real.rpow_pos_of_pos hr _
  have hInv : (ENNReal.ofReal x)⁻¹ = ENNReal.ofReal (r ^ (2*(j:ℝ)-4)) := by
    rw [← ENNReal.ofReal_inv_of_pos hx]
    congr 1
    dsimp [x]
    rw [← Real.rpow_neg hr.le]
    congr 1
    ring
  calc
    _ = (ENNReal.ofReal x)⁻¹ * (ENNReal.ofReal x * endpointAnchoredNorm r p D) := by
      rw [← mul_assoc,ENNReal.inv_mul_cancel (ENNReal.ofReal_ne_zero_iff.mpr hx) ENNReal.ofReal_ne_top,one_mul]
    _ ≤ (ENNReal.ofReal x)⁻¹ * ENNReal.ofReal C := mul_le_mul_left' hBound _
    _ = _ := by rw [hInv,ENNReal.ofReal_mul (Real.rpow_nonneg hr.le _)]

end PAM4D
