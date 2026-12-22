import Critical.AnnulusBallAverage
import Critical.TransitFlatPairs

noncomputable section
namespace Critical.Tangent.Cylindrical.Local
open PAM4D FixedMass TopologicalSpace Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ScoreNoise NNReal FixedMass InnerProductSpace ContinuousMap
local instance panelAverageFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 450000


open Metric



open Channel
variable {n : ℕ}





namespace Lattice

variable {K L : ℕ} {A R : ℝ} {m : Fin K → ℕ}

open scoped Classical
variable {K L j : ℕ} {A R : ℝ} {m : Fin K → ℕ} {level : Fin K → ℕ}
    {r : ℝ} {den : Fin K → ℝ} {hd : ∀ i, Real.exp (-(4*A)) ≤ |den i|}
    {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
    [StandardBorelSpace Ω] [Nonempty Ω]
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    {a : Fin (n+1) → Channel}
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))

local instance panelAverageSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance panelAverageBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
set_option synthInstance.maxHeartbeats 120000

open Critical.Shield.Method.Vary.Gauge (earlier)
variable (cut : ℕ)

theorem panel_norm (h : Prepared m L A R)
    (v : Raw.Readings a UnitTorus (Tag m L) A) {c : Fin j → Channel}
    (hr : 0 < r) (ha : R+2*L+1 ≤ r/2)
    (hw : ∀ i k, (i:Fin j).val ≤ level k → (c i).ε*(c i).φ.radius ≤ r/2/m k)
    (t : UnitTorus) :
    let d := (earlier (h.pairs level den hd) (fun u => u.1.1.val) cut).stencil n
    let V := v.motion W d
    ∀ᵐ z ∂ν₀, ∀ b : ℝ, 0 ≤ b → (∀ p ∈ d.active, ‖V.term t p z‖ ≤ b) →
      ‖push n c (V.raw t z)‖ ≤ (volumePrice K L r * ‖push n c‖)*b := by
  let d := (earlier (h.pairs level den hd) (fun u => u.1.1.val) cut).stencil n
  let V := v.motion W d
  filter_upwards [(ae_ball_iff d.active.countable_toSet).mpr
    (fun p _ => (v.realize W d).identity p.1 t)] with z hz
  intro b hb he
  have hc := volumePrice_nn K L r
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  change ‖((push n c (V.raw t z)) i).val‖ ≤ _
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro x
  let f := (c i).lift.comp (coord (n+1) i)
  have heq : f (V.raw t z) = ∑ p ∈ d.active, f (V.term t p z) := map_sum _ _ _
  let localHits := (hits m L x t r).filter (fun u => u.1.1.1.val < cut)
  have hx : (f (V.raw t z)).val x =
      ∑ p ∈ localHits, (f (V.term t p z)).val x := by
    let g : (c i).signal →ₗ[ℝ] ℝ :=
      {toFun := fun u => u.val x, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl}
    change g (f (V.raw t z)) = ∑ p ∈ localHits, g (f (V.term t p z))
    rw [heq,map_sum]
    symm
    refine Finset.sum_subset ?_ ?_
    · intro p hp
      obtain ⟨hp',hp''⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hp').1,hp''⟩
    intro p hp hx
    obtain ⟨hu,hv⟩ := far h n i (c i) x t ha (hw i) p (Finset.mem_filter.mp hp).1
      (fun hh => hx (Finset.mem_filter.mpr ⟨hh,(Finset.mem_filter.mp hp).2⟩))
    have hu' : g (f (V.h t p.2)) = 0 := hu
    have hv' : g (f (V.primitive t p.1 z)) = 0 := by
      change g (f ((v.realize W d).U p.1 t z)) = 0
      rw [hz p hp]
      exact hv _
    simp only [Motion.term,map_smul,map_sub,hu',hv',smul_zero,sub_zero]
  change ‖(f (V.raw t z)).val x‖ ≤ _
  rw [hx,mul_assoc]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ (‖push n c‖*b)
    (fun p hp => ?_)).trans ?_)
  · refine (ContinuousMap.norm_coe_le_norm _ _).trans ?_
    refine (norm_le_pi_norm ((push n c) (V.term t p z)) i).trans ?_
    exact ((push n c).le_opNorm _).trans (mul_le_mul_of_nonneg_left
      (he p (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1,(Finset.mem_filter.mp hp).2⟩)) (norm_nonneg _))
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr (Finset.card_filter_le _ _)).trans (hit_count h x t hr)) (by positivity)

theorem panel_average (h : Prepared m L A R)
    (b : Raw.Scan Ω UnitTorus (Tag m L) A) {c : Fin j → Channel} (a : Fin (n+1) → Channel)
    (hr : 0 < r) (ha : R+2*L+1 ≤ r/2)
    (hw : ∀ i u, (i:Fin j).val ≤ level u → (c i).ε*(c i).φ.radius ≤ r/2/m u)
    {k : ℕ} (hk : k ≠ 0) {M D : ℝ} (hm : 0 ≤ M) (hD : 0 ≤ D)
    (hb : ∀ (i : Tag m L) t, i.1.1.val < cut → Even.Bound ν₀ (2*k) (b.G i t) M)
    (hc : ∀ i : Fin K, i.val < cut → |mass L / den i| ≤ D)
    {ρ : Measure UnitTorus} [IsProbabilityMeasure ρ] (hA : 1 ≤ A) :
    let d := (earlier (h.pairs level den hd) (fun u => u.1.1.val) cut).stencil n
    let V := (b.readings W a).motion W d
    Even.Bound ν₀ (2*k) (fun z => push n c (V.average ρ z))
      ((volumePrice K L r * ‖push n c‖) *
        (Real.exp (8*A/(2*k)) * (D * ((M+M)+Even.pairCost k*(M+M))))) := by
  let d := (earlier (h.pairs level den hd) (fun u => u.1.1.val) cut).stencil n
  let v := b.readings W a
  let V := v.motion W d
  let C := D * ((M+M)+Even.pairCost k*(M+M))
  have hnn : 0 ≤ Even.pairCost k := zero_le_one.trans (Even.pairCost_one k)
  have hc' : 0 ≤ C := by unfold C; positivity
  have hp := mul_ne_zero (by decide : (2:ℕ) ≠ 0) hk
  let F (z : (ℕ → Ω) × UnitTorus) := push n c (V.raw z.2 z.1)
  have hF : StronglyMeasurable F :=
    (push n c).continuous.comp_stronglyMeasurable (v.measured_raw W d)
  have hcost : 0 ≤ volumePrice K L r * ‖push n c‖ :=
    mul_nonneg (volumePrice_nn _ _ _) (norm_nonneg (push n c))
  have hs : (d.active.card:ℝ) ≤ Real.exp (8*A/(2*k))^(2*k) := by
    refine d.count.trans_eq ?_
    rw [←Real.exp_nat_mul,Nat.cast_mul,Nat.cast_two,mul_div_cancel₀ _ (by positivity)]
  have he (t : UnitTorus) (p : Tag m L × Tag m L) (hx : p ∈ d.active) :
      Even.Bound ν₀ (2*k) (V.term t p) C := by
    have hcut : p.1.1.1.val < cut := (Finset.mem_filter.mp hx).2
    obtain ⟨e,hr,hi,_⟩ := v.single W d t p hx
    let u := -d.weight p.1 p.2/d.denom p.1
    have hu : ‖u‖ ≤ D := by
      rw [Real.norm_eq_abs,show u = -(d.weight p.1 p.2/d.denom p.1) from neg_div _ _,abs_neg]
      exact hc p.1.1.1 hcut
    have hw' := b.conditional_even W a d p.1 t hp (hb _ _ hcut)
    exact (Even.pair hk e hr hi hw' (d.unit t p hx) u).mono
      (mul_le_mul_of_nonneg_right hu (by positivity))
  have hu : Even.Bound ((ν₀).prod ρ) (2*k) F
      ((volumePrice K L r * ‖push n c‖) * (Real.exp (8*A/(2*k)) * C)) := by
    refine Even.Bound.sections hp (by positivity) hF.aestronglyMeasurable ?_
    intro t
    exact Even.Bound.envelope hp d.active hc' hcost (Real.exp_pos _).le hs (he t)
      (hF.comp_measurable (measurable_id.prodMk measurable_const)).aestronglyMeasurable
      (panel_norm (level:=level) (den:=den) (hd:=hd) W cut h v hr ha hw t)
  obtain ⟨q,_⟩ := v.pack W d (ρ:=ρ) hA
  have hw' : (fun z => ∫ t, F (z,t) ∂ρ) =ᵐ[ν₀] (fun z => push n c (V.average ρ z)) := by
    filter_upwards [(q.aggregate.integrable (by norm_num)).prod_right_ae] with z hz
    exact (push n c).integral_comp_comm hz
  have hi := hu.avg hp
  exact ⟨hi.pos,hi.measured.congr hw',(eLpNorm_congr_ae hw'.symm).le.trans hi.upper⟩

end Lattice
end Critical.Tangent.Cylindrical.Local



