import PaperAlignment.FormArcSample
import Critical.LocalUpperEvents

/-! Apply the packing argument also to the latest inserted correction. -/
noncomputable section
namespace Critical.Shield.Alarm
open FixedMass PAM4D MeasureTheory ProbabilityTheory Modes Seed Method Filter
open scoped ENNReal FixedMass Topology
open Classical
local instance arcPackFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 1800000

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier) {q : Seed.Plan β} (m : Method q.setup) {L B : ℝ}
  {scope : Course (Space Ω) m → Prop}

namespace Visit
variable {m} (v : Visit (law P : Measure (Space Ω)) scope) (hv : Regular v.p)

include hv in
theorem nearby_size_inclusive (d j : ℕ) (hj : j ≤ v.j) :
    ((v.nearby d j).card:ℝ) ≤ 3^4*v.p.i.length^(4*d) := by
  have hw := Real.sqrt_pos.mpr (v.p.r.pos (j+1))
  have hu : Real.sqrt (v.p.r.t (j+1)) ≤ 1 :=
    Real.sqrt_le_iff.mpr ⟨zero_le_one,by simpa using v.p.r.unit _ (hj.trans_lt v.inside)⟩
  have hl := v.p.i.length_pos
  have he := (v.p.r.tiles j).overlap hw hu (show 0 < v.p.i.length^d by positivity) v.site.z
  simp only [Set.indicator,Finset.sum_boole] at he
  refine he.trans ((pow_le_pow_left₀ (by positivity)
    (show 2*v.p.i.length^d+1 ≤ 3*v.p.i.length^d by
      linarith only [one_le_pow₀ (n := d) hv.large.le]) 4).trans_eq ?_)
  rw [mul_pow,← pow_mul,Nat.mul_comm d 4]


theorem trusted_through (ha : Regular v.p) (j : ℕ) (hj : j ≤ v.j)
    (h : v.p.trusted (supply P) j) (u : Fin (v.p.r.tiles j).n) :
    (supply P).real (v.p.site j u).relaxed ≤ Real.exp (-(β/2)*v.p.i.length) := by
  refine (h u).trans ?_
  change Seed.deviation (v.p.site j u).i (v.p.site j u).x (v.p.site j u).τ
    ((v.p.site j u).r.t ((v.p.site j u).j + 1)) ≤ _
  rw [← (v.p.site j u).price]
  have hl : β/3 ≤ (v.p.site j u).margin := (ha.margin _ (hj.trans_lt v.inside)).1
  have ht : -(rate (v.p.site j u).margin) ≤ -(β/2) := by
    unfold rate
    linarith only [hl,q.setup.beta]
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right ht v.p.i.length_pos.le)


end Visit

theorem region_price_inclusive (h : m.Profiles) (hl : 0 ≤ L) (hb : 0 < B) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ N : ℝ in atTop,
    ∀ {scope : Course (Space Ω) m → Prop} (v : Visit (law P : Measure (Space Ω)) scope),
    N = v.p.N → ∀ (hp : v.p.Origin W φ L B), ∀ (j : ℕ), j ≤ v.j → v.p.trusted (supply P) j → ∀ d k : ℕ,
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
  refine ⟨4*U+m.separation φ L B,add_pos (by positivity) (m.separation_pos φ L B),?_⟩

  filter_upwards [eventually_ge_atTop T,fits q.setup m.width.B,meshes hs q.setup,meshes hπ q.setup]
    with N hN hfit hv hw
  rintro scope ⟨p,hp',l,hl',v,prev⟩ he hp j hj hprev d' k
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
  have hj' : j < r.k := hj.trans_lt hl'
  let w := Real.sqrt (r.t (j+1))
  have hw' : 0 < w := Real.sqrt_pos.mpr (r.pos _)
  let K := 4*U + m.separation φ L B
  have hK : 0 < K := add_pos (by positivity) (m.separation_pos φ L B)

  let y (p : Fin (r.tiles j).n) := (r.tiles j).center p
  have hv' : Regular z.p := physical_regular W φ m hG hn r fit start hd hm hx
  have hunit : w ≤ 1 := Real.sqrt_le_iff.mpr ⟨zero_le_one,by simpa using r.unit _ hj'⟩
  refine le_trans (OffBall.Source.Rows.tail (a := r.tiles j) (μ := supply P) (c := β/2)
    (N := i.length) hw' hunit hK.le (z.nearby d' j)
    (m.active W φ i r B c d a hn j)
    (fun p => m.major W φ i r B c d a hn j (y p) (U*w))
    (fun p => m.active_major W φ i r B c d a hn j p (mul_pos hU hw') (hz j hj' _))
    (fun p => (measureReal_mono (m.major_loose W φ i r B c d a hn j
      (mul_pos hU hw') (hz j hj' _))).trans (z.trusted_through hv' j hj hprev p))
    k ?_) (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (Nat.cast_nonneg _) (z.nearby_size_inclusive hv' d' j hj) k)
      (Real.exp_pos _).le)
  intro u hdist
  refine major_family W φ i m r B c d a hn j hj' (fun c : Fin k => y (u c).val) (mul_pos hU hw') ?_
  intro r₁ r₂ hr₁
  refine lt_of_le_of_lt ?_ (hdist hr₁)
  have hh := m.separation_bound φ i r hl hb le_rfl j hj'
  have hi' := m.cellRadius_pos r zero_lt_one j
  unfold K w
  linarith only [hh,hi']

end Critical.Shield.Alarm
