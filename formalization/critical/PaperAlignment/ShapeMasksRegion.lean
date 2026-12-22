import PaperAlignment.ShapeMasksTests

/-! Simultaneous support bounds on the full interpolation segment. -/
noncomputable section
namespace Critical.Shield.Alarm
open FixedMass PAM4D MeasureTheory ProbabilityTheory Modes Seed Method Filter
open scoped ENNReal FixedMass Topology
open Classical
local instance masksRegions : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 950000

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ ψ₀ : UnitTorusMollifier) {q : Seed.Plan β} (m : Method q.setup) {L B : ℝ}
  {scope : Course (Space Ω) m → Prop}


open TwoLoop.Return.FinitePart
open Method.PointCut.Look (OnSegment)

theorem vary_region_price (h : m.Profiles) (hl : 0 ≤ L) (hb : 0 < B) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ N : ℝ in atTop,
    ∀ {h₀ : ℝ} (hh₀ : h₀ ∈ Set.Icc (0:ℝ) 1), ∀ {scope : Course (Space Ω) m → Prop} (v : Visit (law P : Measure (Space Ω)) scope),
    N = v.p.N → ∀ (hp : v.p.Origin W (segment φ ψ₀ h₀ hh₀) L B), v.Trusted → ∀ (j : ℕ), j < v.j → ∀ d k : ℕ,
    (law P : Measure (Space Ω)).real
      {z | (k:ℝ)*(2*(K+1)+1)^4 < ((v.lit W hp.regular d j z).card:ℝ)} ≤
        (3^4*v.p.i.length^(4*d))^k * Real.exp (-(β/2*k)*v.p.i.length) := by
  obtain ⟨b,K,hb',hs⟩ := h
  obtain ⟨α,D,hα,_,hc⟩ := Decay.matrix_cost
  obtain ⟨U,hU,hu⟩ := m.physical_stability K hα hb' D
  obtain ⟨T,ht⟩ := q.setup.good
  have hπ : ∀ᶠ w : ℝ in 𝓝[>] 0, 2*Real.pi*w ≤ 1 := by
    have hh : ∀ᶠ w : ℝ in 𝓝[>] 0, w < 1/(2*Real.pi) :=
      nhdsWithin_le_nhds (gt_mem_nhds (by positivity))
    filter_upwards [hh] with w hw
    rw [mul_comm]
    exact ((lt_div_iff₀ (by positivity : 0 < 2*Real.pi)).mp hw).le
  let δ₀ := segment φ ψ₀ 0 ⟨le_rfl,zero_le_one⟩
  refine ⟨4*U+m.separation δ₀ L B,add_pos (by positivity) (m.separation_pos δ₀ L B),?_⟩

  filter_upwards [eventually_ge_atTop T,fits q.setup m.width.B,meshes hs q.setup,meshes hπ q.setup]
    with N hN hfit hv hw
  intro h₀ hh₀
  let φ := segment φ ψ₀ h₀ hh₀
  rintro scope ⟨p,hp',l,hl',v,prev⟩ he hp hprev j hj d' k
  change N = p.N at he
  have ho : p.Origin W φ L B := hp
  obtain ⟨N',i,c,x,G,hG,hn,r,fit,start,hd,hm,hx,heq⟩ := ho
  subst p
  change N = N' at he
  subst N'
  let a := matrixHeat G hG
  let d := matrixKinetic G hG
  let z : Visit (law P : Measure (Space Ω)) scope :=
    ⟨physical W φ m L B N i c x hG hn r,hp',l,hl',v,prev⟩
  have hi := start.low
  have hz := hu i r d hG hn (hfit i hi) (ht N hN i hi) hl hb hm rfl hd
    (by
      intro k hk f hf
      obtain ⟨H',hH',hh⟩ := hf.matrix (G := G) (hG := hG)
      rw [hh]
      intro ψ κ hψ hκ
      exact hc hH' (Real.sqrt_pos.mpr (r.pos _))
        (Real.sqrt_le_iff.mpr ⟨zero_le_one,by simpa using r.unit _ hk⟩) (hw r k hk) hψ hκ) (hv r)
  have hj' : j < r.k := hj.trans hl'
  let w := Real.sqrt (r.t (j+1))
  have hw' : 0 < w := Real.sqrt_pos.mpr (r.pos _)
  let K := 4*U + m.separation φ L B
  have hK : 0 < K := add_pos (by positivity) (m.separation_pos φ L B)
  let y (p : Fin (r.tiles j).n) := (r.tiles j).center p
  let t : PackWindow z := {
    j := j
    old := hj
    cells := z.nearby d' j
    separation := K*w
    active := m.active W φ i r B c d a hn j
    upper p := m.major W φ i r B c d a hn j (y p) (U*w)
    inside p := m.active_major W φ i r B c d a hn j p (mul_pos hU hw') (hz j hj' _)
    relaxed p := m.major_loose W φ i r B c d a hn j (mul_pos hU hw') (hz j hj' _)
    independent := by
      intro k' u hdist
      refine major_family W φ i m r B c d a hn j hj' (fun c : Fin k' => y (u c).val) (mul_pos hU hw') ?_
      intro r₁ r₂ hr₁
      refine lt_of_le_of_lt ?_ (hdist hr₁)
      have hh := m.separation_bound φ i r hl hb le_rfl j hj'
      have hi' := m.cellRadius_pos r zero_lt_one j
      unfold K w
      linarith only [hh,hi'] }
  have hv' : Regular z.p := physical_regular W φ m hG hn r fit start hd hm hx
  have he' := t.estimate hprev hv' k
  refine le_trans (measureReal_mono ?_) (he'.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (Nat.cast_nonneg _) (z.nearby_size hv' d' j hj) k)
    (Real.exp_pos _).le))
  intro ξ hξ
  by_contra ht'
  exact not_lt_of_ge (t.count hK.le (le_refl (K*w)) k ht') hξ


variable {m} {b : ℕ → Visit (law P : Measure (Space Ω)) scope}
private theorem varyPoly (K : ℝ) (d k : ℕ) :
    ∀ᶠ L : ℝ in atTop, |K| * L*((3^4*L^(4*d))^k) ≤ Real.exp (L/2) := by
  let c : ℝ := |K| * (3^4)^k
  let p : ℕ := 1+4*d*k
  have ht := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (↑p)
    (1/2) (by norm_num)).const_mul c
  rw [mul_zero] at ht
  filter_upwards [ht.eventually (gt_mem_nhds zero_lt_one)] with L hL
  rw [Real.rpow_natCast,show -(1/2)*L = -(L/2) by ring,Real.exp_neg,← mul_assoc,← div_eq_mul_inv] at hL
  refine le_trans (le_of_eq ?_) ((div_lt_one (Real.exp_pos _)).mp hL).le
  unfold c p
  rw [pow_add,pow_one,pow_mul L (4*d),mul_pow]
  ring

theorem vary_few {χ : ℕ → UnitTorusMollifier} (hχ : OnSegment χ φ ψ₀) (hp : m.Profiles) (hl : Tendsto (length b) atTop atTop)
    (hr : ∀ n, (b n).p.Origin W (χ n) L B) (hs : ∀ n, (b n).Trusted) (M : ℝ) :
    ∃ (D : ℝ) (_ : 0 ≤ D) (f : Faults b M),
    ∀ d n, f.bad d n = (b n).dense W (hr n).regular d D := by
  have hL := (hr 0).start.hl
  have hB := (hr 0).start.hb
  have hn : Tendsto (fun n => (b n).p.N) atTop atTop :=
    tendsto_atTop_mono (fun n => (show length b n/2 ≤ (b n).p.N by
      change (b n).p.i.length/2 ≤ _
      linarith only [(hr n).high])) (hl.atTop_div_const (by norm_num : (0:ℝ) < 2))
  obtain ⟨A,hA,h⟩ := vary_region_price W φ ψ₀ m hp hL hB
  obtain ⟨k,hk⟩ := exists_nat_gt ((rate M + 1)/(β/2))
  have hb : 0 < β := q.setup.beta
  have he : rate M < β/2*k - 1/2 := by
    linarith only [(div_lt_iff₀ (by positivity : 0 < β/2)).mp hk]
  let D := (k:ℝ)*(2*(A+1)+1)^4
  refine ⟨D,by unfold D; positivity,⟨fun d n => (b n).dense W (hr n).regular d D,?_⟩,
    fun _ _ => rfl⟩
  intro d
  refine ⟨β/2*k-1/2,he,?_⟩
  filter_upwards [hn.eventually h,hl.eventually (varyPoly q.setup.loss.K d k)] with n hc hx
  let v := b n
  let z := hr n
  let μ : Measure (Space Ω) := law P
  let F (j : Fin v.j) := {w | D < ((v.lit W z.regular d j w).card:ℝ)}
  have heq : v.dense W z.regular d D = ⋃ j, F j := by
    ext w
    rw [Set.mem_iUnion]
    exact ⟨fun ⟨j,hj,h⟩ => ⟨⟨j,hj⟩,h⟩,fun ⟨j,h⟩ => ⟨j,j.isLt,h⟩⟩
  have hlow : 0 ≤ v.p.N := by linarith only [z.high,v.p.i.length_pos]
  have hj : (v.j:ℝ) ≤ |q.setup.loss.K| * length b n :=
    ((Nat.cast_le.mpr v.inside.le).trans v.p.r.count).trans
      (mul_le_mul (le_abs_self _) z.start.low hlow (abs_nonneg _))
  rw [← ofReal_measureReal (μ := μ) (s := v.dense W z.regular d D)
    (measure_ne_top μ _),heq]
  apply ENNReal.ofReal_le_ofReal
  let C := (3^4*length b n^(4*d))^k
  let E := Real.exp (-(β/2*k)*length b n)
  have hc' (j : Fin v.j) : μ.real (F j) ≤ C*E := by
    obtain ⟨h₀,hh₀,he⟩ := hχ n
    have hu : v.p.Origin W (segment φ ψ₀ h₀ hh₀) L B := by rw [← he]; exact z
    exact hc hh₀ v rfl hu (hs n) j j.isLt d k
  refine (measureReal_iUnion_fintype_le F).trans ((Finset.sum_le_sum
    (fun j _ => hc' j)).trans ?_)
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_assoc]
  have ht : 0 ≤ C := by have := v.p.i.length_pos; change 0 ≤ (3^4*v.p.i.length^(4*d))^k; positivity
  refine (mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right hj ht).trans hx)
    (show 0 ≤ E from (Real.exp_pos _).le)).trans_eq ?_
  unfold E
  rw [← Real.exp_add]
  congr 1
  ring

end Critical.Shield.Alarm
