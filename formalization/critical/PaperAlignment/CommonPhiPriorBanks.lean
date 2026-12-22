import PaperAlignment.CommonPhiPriorOften

noncomputable section
namespace Critical.Shield.Alarm.Selection
open FixedMass PAM4D MeasureTheory Modes Readout Seed Filter Set
open scoped ENNReal FixedMass ComplexConjugate InnerProductSpace Topology
local instance commonPhiPriorBanksFact1 : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance commonPhiPriorBanksFact2 : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance commonPhiPriorBanksFact3 : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
set_option maxHeartbeats 720000
namespace Shadow


namespace Frame
variable {δ g J α v : ℝ} {K : ℕ → ℝ} {a : ℕ → Frame δ g K}
  {l : Direct.List} {E : ℕ → ℕ → ℝ} {ha : 0 < α}
  {e : EuclideanRealL2}

/-- Each pair of lists may select its own finite collection of older
layers. All indices must be at least the nominal index. -/
def Misses (a : ℕ → Frame δ g K) (ha : 0 < α) (l : Direct.List)
    (E : ℕ → ℕ → ℝ) (J v : ℝ) (U : ℕ → ℕ → Finset ℕ) : Prop :=
  ∀ (i j : ℕ), ∀ᶠ n in atTop, ∃ u ∈ U i j, u+1 ≤ (a n).j →
    excess ((a n).earlier u) ha.le J v (l.probe i).asLp ≤ E i j

variable {U : ℕ → ℕ → Finset ℕ}

theorem bank_norm (h : Lift (fun n => (a n).p) e)
    (hd : 0 < δ) (hg : 0 < g) (hJ : 1 ≤ J) (hv : 0 < v)
    (small : ∀ i, Tendsto (E i) atTop (𝓝 0))
    (hU : ∀ i j u, u ∈ U i j → j ≤ u)
    (x : Tendsto (fun n => (a n).j) atTop atTop → Misses a ha l E J v U) :
    1-v ≤ J*‖e‖^2 := by
  by_cases hk : ∃ k : ℕ, ∃ᶠ n in atTop, (a n).j ≤ k
  · obtain ⟨k,hk⟩ := hk
    obtain ⟨ρ,hρ,hk⟩ := extraction_of_frequently_atTop hk
    have hh := (h.sub hρ).unit (C := K k) (.of_forall fun n => (a (ρ n)).microscopic k (hk n))
    rw [hh,one_pow,mul_one]
    exact (sub_le_self _ hv.le).trans hJ
  have hj : Tendsto (fun n => (a n).j) atTop atTop := by
    refine tendsto_atTop.mpr fun k => ?_
    filter_upwards [not_frequently.mp (fun h => hk ⟨k,h⟩)] with n hn
    exact (lt_of_not_ge hn).le
  obtain ⟨γ,hγ,t,ht,h₁⟩ := isCompact_Icc.tendsto_subseq (fun n => (a n).phase_mem)
  have hp := (one_div_pos.mpr (add_pos zero_lt_one hg)).trans_le hγ.1
  let y := history (a:=a ∘ t) hg (hj.comp ht.tendsto_atTop) hp h₁
  refine recover_often (x:=y) (h.sub ht) hd hv l ha.le ?_
  intro i ε hε
  intro hbad
  have hh := Filter.eventually_curry_iff.mp hbad
  obtain ⟨p,hp'⟩ := Filter.eventually_atTop.1 hh
  obtain ⟨k,hk₁,hk₂⟩ := (((small i).eventually (gt_mem_nhds hε)).and
    (eventually_ge_atTop p)).exists
  have hq : ∀ᶠ n in atTop, ∀ u ∈ U i k, u+1 ≤ (a (t n)).j ∧
      ¬excess ((a (t n)).earlier u) ha.le J v (l.probe i).asLp ≤ ε := by
    refine (eventually_all_finite (U i k).finite_toSet).mpr ?_
    intro u hu
    exact ((hj.comp ht.tendsto_atTop).eventually (eventually_ge_atTop (u+1))).and
      (hp' u (hk₂.trans (hU i k u hu)))
  obtain ⟨n,hq',u,hu,hu'⟩ := (hq.and (ht.tendsto_atTop.eventually (x hj i k))).exists
  exact (hq' u hu).2 ((hu' (hq' u hu).1).trans hk₁.le)

variable {B H : ℝ} (K : ℕ → ℝ)


/-- A finite family of tests controls all layers of every scale once the
period and the bank size are sufficiently large. No matrix tends to the
identity in this assertion. -/
theorem bank_finite (hb : 0 ≤ B) (d : Direct.List) (hd : 0 < δ) (hg : 0 < g)
    (hJ : 1 ≤ J) (hH : 0 ≤ H) (hδ : J*(8*δ*(2*H+1)) < 1)
    (ha : 0 < α) (l : Direct.List) (E : ℕ → ℕ → ℝ)
    (U : ℕ → ℕ → Finset ℕ) (hU : ∀ i j u, u ∈ U i j → j ≤ u)
    (small : ∀ i, Tendsto (E i) atTop (𝓝 0)) :
    ∀ᶠ n : ℕ in atTop, ∀ a : Frame δ g K, (n:ℝ) ≤ a.w.L →
    a.w.width ≤ B * Real.sqrt a.w.t → a.w.width ≤ a.w.radius →
    a.w.probes = (bank hb d n).tests (Real.sqrt a.w.t) →
    scoreAt a.w a.p.y ≤ 2*H →
      ∃ i ≤ n, ∃ j ≤ n, ∀ u ∈ U i j, u+1 ≤ a.j ∧
        E i j < excess (a.earlier u) ha.le J (weight δ H J) (l.probe i).asLp := by
  by_contra hf
  obtain ⟨r,hr,hbad⟩ := extraction_of_frequently_atTop (not_eventually.mp hf)
  push_neg at hbad
  choose a hl hw hi ht hs hx using hbad
  have hp := tendsto_atTop_mono hl (tendsto_natCast_atTop_atTop.comp hr.tendsto_atTop)
  obtain ⟨ρ,e,hρ,h⟩ := extract (p := fun n => (a n).p) hp hw (fun n => (a n).real)
  have he : expanding hb d (fun n => (a n).w) := expanding_of_tests hb d hr.tendsto_atTop ht
  have hd' : Defeat (b := fun n => window (a n).w) hb d (fun n => ray (a n).p) H :=
    ⟨hd,hw,hi,fun _ => rfl,fun n => lower (a n).gap,
     fun n => (score_eq (a n).w (a n).p.y).le.trans (hs n),he⟩
  obtain ⟨hv,hu,hv'⟩ := weight_bounds hd hH hJ hδ
  have hh : 0 < 1-weight δ H J := by linarith only [hu]
  refine (hd'.sub hρ).exclude h ?_ (div_nonneg (zero_le_one.trans hJ) hh.le) hH hv'
  rw [div_mul_eq_mul_div,le_div_iff₀ hh,one_mul]
  refine bank_norm (a := a ∘ ρ) (ha := ha) (l := l) h hd hg hJ hv small hU ?_
  intro hj i j
  have hrr := hr.tendsto_atTop.comp hρ.tendsto_atTop
  filter_upwards [hrr.eventually (eventually_ge_atTop i),hrr.eventually (eventually_ge_atTop j)]
    with n hi hj
  exact hx (ρ n) i hi j hj

end Frame
end Shadow
end Critical.Shield.Alarm.Selection
