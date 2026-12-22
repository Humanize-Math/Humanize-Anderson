import PaperAlignment.FormWeight

/-! The two weighted norms in T:proferr are uniform over all pairs.
We use the finite-scale estimates from RareSelectedWeightedApproximation
before the specialization of one test to a compact smooth PDE probe. -/
noncomputable section
namespace Critical.Shield.Alarm.Weighted
open FixedMass PAM4D MeasureTheory Filter
open scoped ENNReal FixedMass InnerProductSpace Topology
set_option maxHeartbeats 2300000
set_option maxRecDepth 3500

def UniformError (S : ℕ → RealOp) (h : EuclideanRealL2) (t η : ℕ → ℝ) : Prop :=
  ∃ (C : ℝ) (p : ℕ), 0 ≤ C ∧ ∀ j (u v : EuclideanRealL2) (A B : ℝ),
    BoundedTest u A → BoundedTest v B →
    let H := rareEuclideanHeatAtTime (t j)
    ‖⟪S j u,v⟫_ℝ-(∫ x,h x*(H u x*H v x))‖ ≤ C*(η j)^2*((j:ℝ)+1)^p*A*B

theorem uniform_error {d : RareWeightedProbeFamily}
    {G : RareWeightedTestIndex → ℕ → ℝ} {ρ : ℕ → ℕ → ℝ}
    {S : ℕ → RealOp} (a : Weighted d (fun j _ => S j) G ρ)
    {t η : ℕ → ℝ} {P q : ℝ} {h : EuclideanRealL2}
    (ht : ∀ j, 0 < t j) (hG : Matches d G ht h)
    (hη : ∀ j, 0 < η j) (hη₁ : ∀ j, η j ≤ 1) (hP : 0 < P) (hq : 0 < q)
    (hLo : ∀ j, P*q^j ≤ η j)
    (hρ : ∀ j, Tendsto (ρ j) atTop (𝓝 (η j))) :
    UniformError S h t η := by
  obtain ⟨C,p,hC,hError⟩ := a
  let H (j : ℕ) := rareEuclideanHeatAtTime (t j)
  let E (j : ℕ) (u v : EuclideanRealL2) := ‖⟪S j u,v⟫_ℝ-(∫ x,h x*(H j u x*H j v x))‖
  let D := C*(1+|Real.log P|+|Real.log q|)^p
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  let Admissible (u v : EuclideanRealL2) (A B : ℝ) :=
    ∃ R Q i k, u = d.asLp R i ∧ v = d.asLp Q k ∧
      (∀ z, (1+‖z‖)^12*‖d.test R i z‖ ≤ A) ∧ (∀ z, (1+‖z‖)^12*‖d.test Q k z‖ ≤ B)
  have hFine : ∀ᶠ j in atTop, ∀ (u v : EuclideanRealL2) (A B : ℝ), Admissible u v A B → 0 ≤ A → 0 ≤ B →
      (∀ᵐ x ∂(volume : Measure (Coordinates 4)), (1+‖x‖)^12*‖u x‖ ≤ A) →
      (∀ᵐ x ∂(volume : Measure (Coordinates 4)), (1+‖x‖)^12*‖v x‖ ≤ B) →
      E j u v ≤ D*(η j)^2*((j:ℝ)+1)^p*A*B := by
    filter_upwards [hError] with j hj
    intro u v A B huv hA hB _ _
    obtain ⟨R,Q,i,k,rfl,rfl,hFA,hKB⟩ := huv
    let a := rareWeightedProbeNorm (d.test R i)
    let b := rareWeightedProbeNorm (d.test Q k)
    have ha : 0 ≤ a := rareWeightedProbeNorm_nonneg _ (d.compact R i)
    have hb : 0 ≤ b := rareWeightedProbeNorm_nonneg _ (d.compact Q k)
    have haA : a ≤ A := rareWeightedProbeNorm_le _ _ hFA
    have hbB : b ≤ B := rareWeightedProbeNorm_le _ _ hKB
    obtain ⟨e,he,hBound⟩ := hj R Q i k
    have hX : Tendsto (fun _ : ℕ => ⟪S j (d.asLp R i),d.asLp Q k⟫_ℝ) atTop
        (𝓝 ⟪S j (d.asLp R i),d.asLp Q k⟫_ℝ) := tendsto_const_nhds
    have hY := hG j R Q i k
    rw [rareLinearDiagonal_inner] at hY
    have hLocal := rare_selected_weightedError_of_endpoint_limits (hη j) (hη₁ j) hP hq hC
      (mul_nonneg ha hb) j p (hLo j) (ρ j) (fun _ ↦ ⟪S j (d.asLp R i),d.asLp Q k⟫_ℝ)
      (G (j,R,Q,i,k)) e (hρ j) hX hY he hBound
    refine hLocal.trans ?_
    change D*(η j)^2*((j:ℝ)+1)^p*(a*b) ≤ _
    rw [mul_assoc (D*(η j)^2*((j:ℝ)+1)^p) A B]
    exact mul_le_mul_of_nonneg_left (mul_le_mul haA hbB hb hA) (by positivity)
  obtain ⟨C',hC',hEvery⟩ := exists_weighted_coarseScales_extension η t hη ht p S h Admissible hD hFine
  refine ⟨C',p,hC',fun j u v A B hu hv => ?_⟩
  let F (u v : EuclideanRealL2) := ⟪S j u,v⟫_ℝ-(∫ x,h x*(H j u x*H j v x))
  have hl (v) : Continuous (fun u => F u v) :=
    continuous_rarePotential_weightedError_left (ht j) h v (S j)
  have hr (u) : Continuous (F u) :=
    continuous_rarePotential_weightedError_right (ht j) h u (S j)
  refine passage hl hr ?_ u v hu hv
  rintro f g ⟨x,hx,hf,hA⟩ ⟨y,hy,hg,hB⟩
  refine d.limit_bound F hl hr (C'*(η j)^2*((j:ℝ)+1)^p) ?_
    x y hx hy f g hf hg A B hA hB
  intro R Q i b F K hF hK'
  have hFa : 0 ≤ F := (by positivity : 0 ≤ (1+‖(0:Coordinates 4)‖)^12*‖d.test R i 0‖).trans (hF 0)
  have hKa : 0 ≤ K := (by positivity : 0 ≤ (1+‖(0:Coordinates 4)‖)^12*‖d.test Q b 0‖).trans (hK' 0)
  exact hEvery j (d.asLp R i) (d.asLp Q b) F K ⟨R,Q,i,b,rfl,rfl,hF,hK'⟩ hFa hKa
    ((d.coe_asLp R i).mono fun x hx ↦ by rw [hx]; exact hF x)
    ((d.coe_asLp Q b).mono fun x hx ↦ by rw [hx]; exact hK' x)

end Critical.Shield.Alarm.Weighted