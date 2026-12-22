import Critical.JointScanFlow

/-! Transfer from the all-tape localization results to a scan. Both
test radii here and below refer to the unmodified physical mesh. -/
noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source.Scan
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method Set Mass
open scoped FixedMass Topology InnerProductSpace NNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 920000


section
variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop} {v : Visit (law P : Measure (Space Ω)) scope}
  (r : Track v) {j : ℕ} {x : ℝ}

theorem field_real (h : v.p.Origin W φ L B) (hj : j ≤ r.k)
    (hx : x ∈ Icc (r.logRadius j) (r.logRadius (j+1))) (z : Space Ω) (f : UnitTorusL2) :
    unitTorusL2Conjugation (r.field j x z f) = r.field j x z (unitTorusL2Conjugation f) := by
  let b := Classical.choice (r.exists_field h.regular hj hx z)
  have hi (u) : unitTorusL2Conjugation (b.R u) = b.R (unitTorusL2Conjugation u) := by
    let l : UnitTorusDomain := ⟨b.R u,b.eqn.inDomain _⟩
    have hc := b.eqn.inverse_apply (unitTorusDomainConjugation l)
    rw [h.reflects j z (pos x),show Local.op v.p.a ((v.p.pre j).A z) (radiusTime x) l = u from b.eqn.apply_inverse _] at hc
    exact hc.symm
  rw [r.field_eq j x z b]
  have hk (g) : unitTorusL2Conjugation ((v.p.pre j).V z g) =
      (v.p.pre j).V z (unitTorusL2Conjugation g) := h.real j z g
  simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.neg_apply,
    ContinuousLinearMap.mul_apply,map_add,map_neg,hk,hi]

def slope (j : ℕ) (x : ℝ) (ψ : Test) : Space Ω → ℝ :=
  observed (supply P) id (raw (Force.eighth x) ∘ r.velocity j x) ψ

theorem slope_eq (h : v.p.Origin W φ L B) (hj : j ≤ r.k)
    (hx : x ∈ Icc (r.logRadius j) (r.logRadius (j+1))) (ψ : Test) :
    slope r j x ψ = insertion (supply P) (Force.eighth x) (r.field j x)
      (Gaussian.link v.p.a x) ψ := by
  have he : raw (Force.eighth x) ∘ r.velocity j x =
      triple (Gaussian.link v.p.a x) ∘ raw (Force.eighth x) ∘ r.field j x :=
    funext fun z => velocity_pair _ _ _ (r.field_symm h hj hx z) (field_real r h hj hx z)
  rw [slope,insertion,he]

end

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier) {q : Seed.Plan β} (m : Method q.setup) {L B : ℝ}
  {scope : Course (Space Ω) m → Prop} {v : Visit (law P : Measure (Space Ω)) scope}
  {a A z₁ S T : ℝ}


theorem kernel_cost (q : Seed.Plan β) (ha : 0 < a) :
    ∃ C γ : ℝ, 0 ≤ C ∧ 0 < γ ∧ ∀ {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
      {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
      {φ : UnitTorusMollifier} {m : Method q.setup} {L B : ℝ}
      {scope : Course (Space Ω) m → Prop} {v : Visit (law P : Measure (Space Ω)) scope}
      (r : Track v), v.p.Origin W φ L B → ∀ {j}, j ≤ r.k →
      ∀ {x : ℝ}, x ∈ Icc (r.logRadius j) (r.logRadius (j+1)) →
      Real.exp x ≤ 1 → 2*Real.pi*Real.exp x ≤ 1 → ∀ {t : ℝ} (ht : 0 < t),
      t = a*(Real.exp x)^2 → 4*t ≤ 1 → ∀ z, KernelCost ht (Real.exp x) C γ (r.field j x z) := by
  obtain ⟨C,γ,hc,hγ,h⟩ := Mass.kernel_exponential ha (mul_pos (by norm_num : (0:ℝ) < 10)
    q.setup.pos) (by unfold heatCost; positivity : 0 ≤ heatCost)
  refine ⟨C,γ,hc,hγ,?_⟩
  intro Ω _ P W φ m L B scope v r ho j hj x hx hw hπ t ht he htime z u y
  let p := r.medium ho hj hx z
  have hp : p.effective = r.field j x z := (r.medium_eq ho hj hx z).2
  have he' : Decay.Prepared p.U (Real.exp x) heatCost := by
    rw [show p.U = _ from (r.medium_eq ho hj hx z).1]
    exact ho.prepared ((hj.trans r.prior).trans_lt v.inside) z (Real.exp_pos _) (r.interval hx).1
  obtain ⟨G,hG,hd,ha⟩ := ho.represent 0
  have he'' {d : Kinetic} {a : RealAxis.HeatSymbol}
      (p : Medium a d ((Real.exp x)^2) (10*q.setup.δ))
      (hd : d = matrixKinetic G hG) (ha : a = matrixHeat G hG)
      (hu : Decay.Prepared p.U (Real.exp x) heatCost) :
      ‖physicalHeatSmoothedKernel ht p.effective (u,y)‖ ≤ C/(Real.exp x)^6*edge γ (Real.exp x) u y := by
    subst d a
    exact h (Real.exp_pos _) hw hπ ht he htime hG p hu _ _
  rw [← hp]
  exact (mul_le_mul_of_nonneg_left (he'' p hd ha he') (by positivity)).trans_eq (by field_simp)


theorem velocities (h : m.Profiles) (hl : 0 ≤ L) (hb : 0 < B)
    (hz₁ : 0 < z₁) (ha : 0 < a) (hA : 1 ≤ A) (hs : 0 ≤ S) (htest : 0 ≤ T) (k : ℕ) :
    ∃ C N₀ : ℝ, 1 ≤ C ∧ ∀ {s : Course (Space Ω) m → Prop}
      {v : Visit (law P : Measure (Space Ω)) s}, v.p.Origin W φ L B → N₀ ≤ v.p.i.length →
      ∀ (r : Track v) (j : ℕ), j ≤ r.k →
      ∀ (x : ℝ), x ∈ Icc (r.logRadius j) (r.logRadius (j+1)) →
      ∀ {z₀ : ℝ}, 0 ≤ z₀ → z₀ ≤ z₁ → z₀^2 ≤ S*(1+Real.log v.p.i.length)^k/v.p.i.length →
        RoughWindow (supply P) (r.field j x) (Force.eighth x) (Real.exp x)
          v.p.i.length z₀ z₁ a A →
      ∀ {R : ℝ}, Real.exp x ≤ R → ∀ ψ : Test,
        (∀ u v, ‖ψ (u,v)‖ ≤ (T/R^2)*coarsePolynomialWeight R u) →
        Nonempty (Colored (supply P) v.p.i.length (Real.exp x/R) C k (slope r j x ψ)) := by
  obtain ⟨D,γ,hd,hγ,hM⟩ := Gaussian.link_bound
  obtain ⟨C,hC,hc⟩ := physical_flow W φ m h hl hb (by norm_num : (0:ℝ) < 1/8) (1/8)
    hγ hd hz₁ ha hA hs htest k
  obtain ⟨N₀,hN₀⟩ := eventually_atTop.1 (hc.and (fits q.setup (2*Real.pi)))
  refine ⟨C,2*N₀,hC,?_⟩
  intro s v ho hlen r j hj x hx z₀ hz hzz hprice htail R hR ψ hψ
  obtain ⟨h₁,h₂⟩ := r.interval hx
  have hj' := (hj.trans r.prior).trans_lt v.inside
  let e (z) := Classical.choice (r.exists_field ho.regular hj hx z)
  have he (z) : r.field j x z =
      -(v.p.pre j).V z + (v.p.pre j).V z * (e z).R * (v.p.pre j).V z := by
    exact r.field_eq j x z (e z)
  rw [slope_eq r ho hj hx ψ]
  generalize hV : r.field j x = V at he htail ⊢
  let b := e
  generalize he' : e = e' at he
  clear b he' e
  have hn := ho.high
  generalize hp : v.p = p at *
  obtain ⟨N,i,c,ξ,G,hG,hn',u,_,start,hd',hm,_,rfl⟩ := ho
  change u.t j ≤ (Real.exp x)^2 at h₁
  change (Real.exp x)^2 ≤ u.t (j+1) at h₂
  change j < u.k at hj'
  change 2*N₀ ≤ i.length at hlen
  change i.length ≤ 2*N at hn
  obtain ⟨hcost,hfit⟩ := hN₀ N (by linarith only [hn,hlen])
  have hw : Real.exp x ≤ 1 :=
    le_of_sq_le_sq (by rw [one_pow]; exact h₂.trans (u.unit _ hj')) zero_le_one
  have hπ := (mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le h₂)
    (by positivity : 0 ≤ 2*Real.pi)).trans ((hfit i start.low).patch u _ hj')
  have ht : 1/8*(Real.exp x)^2 = radiusTime x/8 := by unfold radiusTime; ring
  have ht' : 4*(radiusTime x/8) ≤ 1 := by
    unfold radiusTime
    linarith only [pow_le_one₀ (Real.exp_pos x).le hw (n := 2)]
  rw [show V = _ from funext he] at htail ⊢
  exact hcost i u hG hn' start.low hm hd' j hj' (Real.exp_pos x) h₁ h₂ hR (Force.eighth x)
    ht.le ht.ge ht' e' hz hzz hprice htail (hM hG x hw hπ) ψ hψ


variable {f : ℝ}

theorem point_window (hf : 0 < f) (ha : 0 < a) :
    ∃ K N₀ : ℝ, 0 < K ∧ ∀ {s : Course (Space Ω) m → Prop}
      {v : Visit (law P : Measure (Space Ω)) s}, v.p.Origin W φ L B → N₀ ≤ v.p.i.length →
      ∀ (r : Track v) (j : ℕ), j ≤ r.k →
      ∀ (x : ℝ), x ∈ Icc (r.logRadius j) (r.logRadius (j+1)) →
      ∀ {z₁ : ℝ}, z₁ ≤ 1 →
        SmallPoints (supply P) (r.field j x) (Force.eighth x) (Real.exp x)
          v.p.i.length (roughThreshold f v.p.i.length 4) z₁ K a →
        RoughWindow (supply P) (r.field j x) (Force.eighth x) (Real.exp x)
          v.p.i.length (roughThreshold f v.p.i.length 4) z₁ (a/2) 1 := by
  obtain ⟨A,b,hA,hb,h⟩ := kernel_cost q (show (0:ℝ) < 1/8 by norm_num)
  obtain ⟨D,c,hD,hc,hd⟩ := kernel_cost q (show (0:ℝ) < 1/16 by norm_num)
  obtain ⟨E,hE,hs⟩ := modulus hD
  obtain ⟨K,hK,hg⟩ := point_to_window hA hb hE hf ha
  obtain ⟨N₀,hN₀⟩ := eventually_atTop.1 (fits q.setup (2*Real.pi))
  obtain ⟨M,hM⟩ := eventually_atTop.1 hg
  refine ⟨K,max M (2*N₀),hK,?_⟩
  intro s v ho hlen r j hj x hx z₁ hz₁ hp
  have hn : N₀ ≤ v.p.N := by linarith only [le_of_max_le_right hlen,ho.high]
  have h₂ := (r.interval hx).2
  have hj' := (hj.trans r.prior).trans_lt v.inside
  have hw : Real.exp x ≤ 1 :=
    le_of_sq_le_sq (by rw [one_pow]; exact h₂.trans (v.p.r.unit _ hj')) zero_le_one
  have hπ := (mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le h₂)
    (by positivity : 0 ≤ 2*Real.pi)).trans ((hN₀ v.p.N hn v.p.i ho.start.low).patch v.p.r _ hj')
  have ht : 4*(radiusTime x/8) ≤ 1 := by
    unfold radiusTime
    linarith only [pow_le_one₀ (Real.exp_pos x).le hw (n := 2)]
  have he := h r ho hj hx hw hπ (Force.eighth x) (by unfold radiusTime; ring) ht
  have he' := hd r ho hj hx hw hπ (half_pos (Force.eighth x)) (by unfold radiusTime; ring)
    (by linarith only [ht])
  exact hM _ (le_of_max_le_left hlen) (Real.exp_pos x) hw (Force.eighth x) hz₁ he
    (fun z => hs x hw hc _ (he' z)) hp

theorem points (h : m.Profiles) (hl : 0 ≤ L) (hb : 0 < B)
    (hz₁ : 0 < z₁) (hu : z₁ ≤ 1) (ha : 0 < a) (hf : 0 < f) (htest : 0 ≤ T) :
    ∃ K C N₀ : ℝ, 0 < K ∧ 1 ≤ C ∧ ∀ {s : Course (Space Ω) m → Prop}
      {v : Visit (law P : Measure (Space Ω)) s}, v.p.Origin W φ L B → N₀ ≤ v.p.i.length →
      ∀ (r : Track v) (j : ℕ), j ≤ r.k →
      ∀ (x : ℝ), x ∈ Icc (r.logRadius j) (r.logRadius (j+1)) →
        SmallPoints (supply P) (r.field j x) (Force.eighth x) (Real.exp x)
          v.p.i.length (roughThreshold f v.p.i.length 4) z₁ K a →
      ∀ {R : ℝ}, Real.exp x ≤ R → ∀ ψ : Test,
        (∀ u v, ‖ψ (u,v)‖ ≤ (T/R^2)*coarsePolynomialWeight R u) →
        Nonempty (Colored (supply P) v.p.i.length (Real.exp x/R) C 8 (slope r j x ψ)) := by
  obtain ⟨K,M,hK,hg⟩ := point_window (L := L) (B := B) W φ m hf ha
  obtain ⟨C,N,hC,hc⟩ := velocities W φ m h hl hb hz₁ (half_pos ha) le_rfl (sq_nonneg f) htest 8
  obtain ⟨D,hd⟩ := eventually_atTop.1
    ((tendsto_roughThreshold_atTop_zero f 4).eventually (gt_mem_nhds hz₁))
  refine ⟨K,C,max (max M N) (max D 1),hK,hC,?_⟩
  intro s v ho hlen r j hj x hx hp
  obtain ⟨hm,hn⟩ := max_le_iff.mp (le_of_max_le_left hlen)
  obtain ⟨hd',hi⟩ := max_le_iff.mp (le_of_max_le_right hlen)
  have he := finalRoughThreshold_normalization (strength := f) v.p.i.length_pos 4
  have he' : roughThreshold f v.p.i.length 4 ^ 2 ≤
      f^2*(1+Real.log v.p.i.length)^8/v.p.i.length := by
    rw [le_div_iff₀ v.p.i.length_pos,mul_comm]
    exact he.le
  intro R hR
  exact hc ho hn r j hj x hx (threshold hf hi).le (hd _ hd').le he' (hg ho hm r j hj x hx hu hp) hR


end Critical.Shield.Alarm.OffBall.Source.Scan
