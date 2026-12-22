import PaperAlignment.ShapePalette
import Critical.JointScanSuffix

/-! A common scan threshold, before choosing the current member of
the segment or the particular suffix of the mesh. -/
noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source.Scan
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method Set Mass
open TwoLoop.Return.FinitePart
open scoped FixedMass Topology InnerProductSpace NNReal
local instance scanSegmentFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 920000

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ χ : UnitTorusMollifier) {q : Seed.Plan β} (m : Method q.setup) {L B : ℝ}
  {scope : Course (Space Ω) m → Prop} {v : Visit (law P : Measure (Space Ω)) scope}
  {a A z₁ S T H J f c : ℝ}


theorem segment_velocities (h : m.Profiles) (hl : 0 ≤ L) (hb : 0 < B)
    (hz₁ : 0 < z₁) (ha : 0 < a) (hA : 1 ≤ A) (hs : 0 ≤ S) (htest : 0 ≤ T) (k : ℕ) :
    ∃ C N₀ : ℝ, 1 ≤ C ∧ ∀ {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Icc (0:ℝ) 1), ∀ {s : Course (Space Ω) m → Prop}
      {v : Visit (law P : Measure (Space Ω)) s}, v.p.Origin W (segment φ χ t₀ ht₀) L B → N₀ ≤ v.p.i.length →
      ∀ (r : Track v) (j : ℕ), j ≤ r.k →
      ∀ (x : ℝ), x ∈ Icc (r.logRadius j) (r.logRadius (j+1)) →
      ∀ {z₀ : ℝ}, 0 ≤ z₀ → z₀ ≤ z₁ → z₀^2 ≤ S*(1+Real.log v.p.i.length)^k/v.p.i.length →
        RoughWindow (supply P) (r.field j x) (Force.eighth x) (Real.exp x)
          v.p.i.length z₀ z₁ a A →
      ∀ {R : ℝ}, Real.exp x ≤ R → ∀ ψ : Test,
        (∀ u v, ‖ψ (u,v)‖ ≤ (T/R^2)*coarsePolynomialWeight R u) →
        Nonempty (Colored (supply P) v.p.i.length (Real.exp x/R) C k (slope r j x ψ)) := by
  obtain ⟨D,γ,hd,hγ,hM⟩ := Gaussian.link_bound
  obtain ⟨C,hC,hc⟩ := segment_physical_flow W φ χ m h hl hb (by norm_num : (0:ℝ) < 1/8) (1/8)
    hγ hd hz₁ ha hA hs htest k
  obtain ⟨N₀,hN₀⟩ := eventually_atTop.1 (hc.and (fits q.setup (2*Real.pi)))
  refine ⟨C,2*N₀,hC,?_⟩
  intro t₀ ht₀ s v ho hlen r j hj x hx z₀ hz hzz hprice htail R hR ψ hψ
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
  exact hcost ht₀ i u hG hn' start.low hm hd' j hj' (Real.exp_pos x) h₁ h₂ hR (Force.eighth x)
    ht.le ht.ge ht' e' hz hzz hprice htail (hM hG x hw hπ) ψ hψ

theorem segment_point_window (hf : 0 < f) (ha : 0 < a) :
    ∃ K N₀ : ℝ, 0 < K ∧ ∀ {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Icc (0:ℝ) 1), ∀ {s : Course (Space Ω) m → Prop}
      {v : Visit (law P : Measure (Space Ω)) s}, v.p.Origin W (segment φ χ t₀ ht₀) L B → N₀ ≤ v.p.i.length →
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
  intro t₀ ht₀ s v ho hlen r j hj x hx z₁ hz₁ hp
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

theorem segment_points (h : m.Profiles) (hl : 0 ≤ L) (hb : 0 < B)
    (hz₁ : 0 < z₁) (hu : z₁ ≤ 1) (ha : 0 < a) (hf : 0 < f) (htest : 0 ≤ T) :
    ∃ K C N₀ : ℝ, 0 < K ∧ 1 ≤ C ∧ ∀ {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Icc (0:ℝ) 1), ∀ {s : Course (Space Ω) m → Prop}
      {v : Visit (law P : Measure (Space Ω)) s}, v.p.Origin W (segment φ χ t₀ ht₀) L B → N₀ ≤ v.p.i.length →
      ∀ (r : Track v) (j : ℕ), j ≤ r.k →
      ∀ (x : ℝ), x ∈ Icc (r.logRadius j) (r.logRadius (j+1)) →
        SmallPoints (supply P) (r.field j x) (Force.eighth x) (Real.exp x)
          v.p.i.length (roughThreshold f v.p.i.length 4) z₁ K a →
      ∀ {R : ℝ}, Real.exp x ≤ R → ∀ ψ : Test,
        (∀ u v, ‖ψ (u,v)‖ ≤ (T/R^2)*coarsePolynomialWeight R u) →
        Nonempty (Colored (supply P) v.p.i.length (Real.exp x/R) C 8 (slope r j x ψ)) := by
  obtain ⟨K,M,hK,hg⟩ := segment_point_window (L := L) (B := B) W φ χ m hf ha
  obtain ⟨C,N,hC,hc⟩ := segment_velocities W φ χ m h hl hb hz₁ (half_pos ha) le_rfl (sq_nonneg f) htest 8
  obtain ⟨D,hd⟩ := eventually_atTop.1
    ((tendsto_roughThreshold_atTop_zero f 4).eventually (gt_mem_nhds hz₁))
  refine ⟨K,C,max (max M N) (max D 1),hK,hC,?_⟩
  intro t₀ ht₀ s v ho hlen r j hj x hx hp
  obtain ⟨hm,hn⟩ := max_le_iff.mp (le_of_max_le_left hlen)
  obtain ⟨hd',hi⟩ := max_le_iff.mp (le_of_max_le_right hlen)
  have he := finalRoughThreshold_normalization (strength := f) v.p.i.length_pos 4
  have he' : roughThreshold f v.p.i.length 4 ^ 2 ≤
      f^2*(1+Real.log v.p.i.length)^8/v.p.i.length := by
    rw [le_div_iff₀ v.p.i.length_pos,mul_comm]
    exact he.le
  intro R hR
  exact hc ht₀ ho hn r j hj x hx (threshold hf hi).le (hd _ hd').le he' (hg ht₀ ho hm r j hj x hx hu hp) hR

theorem segment_drift_cost (htest : 0 ≤ T) :
    ∃ C N₀ : ℝ, 0 ≤ C ∧ ∀ {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Icc (0:ℝ) 1), ∀ {s : Course (Space Ω) m → Prop}
      {v : Visit (law P : Measure (Space Ω)) s}, v.p.Origin W (segment φ χ t₀ ht₀) L B → N₀ ≤ v.p.i.length →
      ∀ (r : Track v) (j : ℕ), j ≤ r.k →
      ∀ (x : ℝ), x ∈ Icc (r.logRadius j) (r.logRadius (j+1)) →
      ∀ {R : ℝ}, Real.exp x ≤ R → ∀ d : Probe R T, x ≤ d.stop → ∀ z, |drift r d j x z| ≤ C/(Real.exp x/R)^2 := by
  obtain ⟨A,b,hA,hb,h⟩ := kernel_cost q (show (0:ℝ) < 1/8 by norm_num)
  obtain ⟨D,γ,hd,hγ,hM⟩ := Gaussian.link_bound
  obtain ⟨C,hC,hc⟩ := triple_cost hb hγ hA hd
  obtain ⟨N₀,hN₀⟩ := eventually_atTop.1 (fits q.setup (2*Real.pi))
  refine ⟨2*(C*T),2*N₀,by positivity,?_⟩
  intro t₀ ht₀ s v ho hlen r j hj x hx R hR d hu z
  have hn : N₀ ≤ v.p.N := by linarith only [hlen,ho.high]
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
  have hr := lt_of_lt_of_le (Real.exp_pos x) hR
  obtain ⟨G,hG,_,hs⟩ := ho.reference j
  have hm : Link (Gaussian.link v.p.a x) (Real.exp x) D γ := by rw [hs]; exact hM hG x hw hπ
  have hh (u : Space Ω) : |d.eval (r.velocity j x u)| ≤ C*T/(Real.exp x/R)^2 := by
    let V := r.field j x u
    have hk (p y : UnitTorus) :
        |Source.raw (Force.eighth x) V (p,y)| ≤ A*(Real.exp x)⁻¹^6*edge b (Real.exp x) p y := by
      refine (Complex.abs_re_le_norm (physicalHeatSmoothedKernel (Force.eighth x) V (p,y))).trans ?_
      rw [inv_pow,← div_eq_mul_inv,div_mul_eq_mul_div,le_div_iff₀ (by positivity),mul_comm]
      exact he u p y
    rw [← d.pair x hu,physicalFullKernelCellPairing,univ_prod_univ,Measure.restrict_univ]
    change |∫ p, d.test (radiusTime x/8) p * Source.raw (Force.eighth x) (V*connector v.p.a x*V) p
      ∂haar| ≤ _
    rw [velocity_pair _ _ _ (r.field_symm ho hj hx u) (field_real r ho hj hx u)]
    exact hc (Real.exp_pos x) hr htest _ _ _ (d.left _ hu) hk hm
  have hi := norm_integral_le_of_norm_le_const (μ := supply P) (f := fun u => d.eval (r.velocity j x u))
    (C := C*T/(Real.exp x/R)^2) (.of_forall fun u => by rw [Real.norm_eq_abs]; exact hh u)
  rw [measureReal_univ_eq_one,mul_one,Real.norm_eq_abs] at hi
  exact (abs_sub _ _).trans ((add_le_add (hh z) hi).trans_eq (by ring))

theorem segment_prices (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ χ : UnitTorusMollifier) (m : Method q.setup)
    (h : m.Profiles) (hl : 0 ≤ L) (hb : 0 < B) (hz₁ : 0 < z₁) (hu : z₁ ≤ 1)
    (ha : 0 < c) (hf : 0 < f) (htest : 0 ≤ T) (hH : 1 ≤ H) (hj : 0 < J) :
    ∃ K C N₀ : ℝ, 0 < K ∧ 0 < C ∧ ∀ {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Icc (0:ℝ) 1), ∀ {s : Course (Space Ω) m → Prop}
      {v : Visit (law P : Measure (Space Ω)) s}, v.p.Origin W (segment φ χ t₀ ht₀) L B → N₀ ≤ v.p.i.length →
      ∀ (r : Track v) {R : ℝ} (d : Probe R T), Prices r d H C J f z₁ c K := by
  obtain ⟨K,U,N₁,hK,hU,h₁⟩ := segment_points W φ χ m h hl hb hz₁ hu ha hf htest
  obtain ⟨V,N₂,hV,h₂⟩ := segment_jumps W φ χ m h hl hb htest 8
  obtain ⟨D,N₃,hD,h₃⟩ := segment_drift_cost (L := L) (B := B) W φ χ m htest
  let A := U+V+D+2*H
  have hh : 0 < H := zero_lt_one.trans_le hH
  have hu' : 0 < U := zero_lt_one.trans_le hU
  have hv : 0 < V := zero_lt_one.trans_le hV
  have hA : 0 < A := by unfold A; positivity
  have hh' : H ≤ A/2 := by unfold A; linarith
  obtain ⟨N₄,h₄⟩ := eventually_atTop.1 ((arc_charge (μ := supply P) hA hj.le).and
    ((Colored.bound (μ := supply P) hA hj 8).and (eventually_ge_atTop (1:ℝ))))
  let C := max (arcFactor A J) (Colored.coeff A J)
  refine ⟨K,C,max (max N₁ N₂) (max N₃ N₄),hK,
    lt_of_lt_of_le (arcFactor_pos hA hj.le) (le_max_left _ _),?_⟩
  intro t₀ ht₀ s v ho hlen r R d
  obtain ⟨hn₁,hn₂⟩ := max_le_iff.mp (le_of_max_le_left hlen)
  obtain ⟨hn₃,hn₄⟩ := max_le_iff.mp (le_of_max_le_right hlen)
  obtain ⟨harc,hjump,hL⟩ := h₄ _ hn₄
  have hlog := Real.log_nonneg hL
  constructor
  · intro j hj a b hab hl' hd hR hstop hlog' hsmall
    have hr := lt_of_lt_of_le (Real.exp_pos b) hR
    have hq : 0 < Real.exp b/R := by positivity
    obtain ⟨⟨u⟩,⟨w⟩,hderiv⟩ := path_moments r d ho hj hab
    refine (measureReal_mono ?_).trans (harc hl' hd hr
      (hlog'.trans (mul_le_mul_of_nonneg_right hh' (by positivity))) u w hderiv ?_ ?_)
    · exact fun _ hz => lt_of_le_of_lt (price_mono (le_max_left _ _) hq) hz
    · intro t ht z
      have ht' := (Real.exp_le_exp.mpr ht.2).trans hR
      exact (h₃ ht₀ ho hn₃ r j hj t (hab ht) ht' d (ht.2.trans hstop) z).trans (div_le_div_of_nonneg_right
        (by unfold A; linarith) (sq_nonneg _))
    · intro t ht
      have ht' := (Real.exp_le_exp.mpr ht.2).trans hR
      change Nonempty (Colored _ _ _ _ _ (drift r d j t))
      rw [drift_eq r d j (ht.2.trans hstop)]
      have hp := d.left t (ht.2.trans hstop)
      obtain ⟨g⟩ := h₁ ht₀ ho hn₁ r j hj t (hab ht) (hsmall t ht) ht' _ hp
      exact ⟨g.inflate hu'.le (by unfold A; linarith) hL (by positivity)⟩
  · intro j hj b hR hstop hlog'
    have hr := lt_of_lt_of_le (Real.exp_pos b) hR
    have hq : 0 < Real.exp b/R := by positivity
    have he : crossRadius v.p.r j ≤ R := (jump_radius r hj).symm.le.trans hR
    have hp := d.left b hstop
    obtain ⟨g⟩ := h₂ ht₀ ho hn₂ r j hj he _ hp
    rw [← place_jump r d ho hj hstop,← jump_radius r hj] at g
    refine (measureReal_mono ?_).trans (hjump hq (hlog'.trans
      (mul_le_mul_of_nonneg_right (hh'.trans (half_le_self hA.le)) (by positivity)))
      (g.inflate hv.le (by unfold A; linarith) hL hq))
    exact fun _ hz => lt_of_le_of_lt (price_mono (le_max_right _ _) hq) hz

theorem segment_tested_path (h : m.Profiles) (hl : 0 ≤ L) (hb : 0 < B) (hz₁ : 0 < z₁) (hu : z₁ ≤ 1)
    (ha : 0 < c) (hf : 0 < f) (htest : 0 ≤ T) (hH : 1 ≤ H) (hj : 0 ≤ J) :
    ∃ K D N₀ : ℝ, 0 < K ∧ 0 < D ∧ ∀ {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Icc (0:ℝ) 1), ∀ {s : Course (Space Ω) m → Prop}
      {v : Visit (law P : Measure (Space Ω)) s}, v.p.Origin W (segment φ χ t₀ ht₀) L B → N₀ ≤ v.p.i.length →
      ∀ (r : Track v) {R : ℝ} (d : Probe R T) {p l : ℕ} {a b η : ℝ},
        Segment r p l a b R H → b ≤ d.stop → SmallSegment r p l a b f z₁ c K →
        Real.exp b/R ≤ η → η ≤ 1 →
        (supply P).real {z | D*envelope v.p.i.length η 8 <
          |reading r d l b z - reading r d p a z|} ≤ Real.exp (-(J*v.p.i.length)) := by
  obtain ⟨K,C,N₁,hK,hC,h₁⟩ := segment_prices W φ χ m h hl hb hz₁ hu ha hf htest hH
    (show 0 < J+1 by positivity)
  obtain ⟨D,hD,h₂⟩ := Suffix.total (μ := supply P) (add_pos hC hC) hH (stride_pos q.setup) J
  obtain ⟨N₂,hN⟩ := eventually_atTop.1 (h₂.and (eventually_ge_atTop (1:ℝ)))
  refine ⟨K,D,max N₁ N₂,hK,hD,?_⟩
  intro t₀ ht₀ s v ho hlen r R d p l a b η seg hstop hsmall hη hu'
  obtain ⟨ht,hL⟩ := hN _ (le_of_max_le_right hlen)
  exact seg.sum hH hC hL (h₁ ht₀ ho (le_of_max_le_left hlen) r d) hstop hsmall
    (fun X Y => ht (seg.layout hH hL) X Y hη hu')

end Critical.Shield.Alarm.OffBall.Source.Scan
end
