import Critical.ClockProfileScheme

/-! The kinetic bound on a real stopped schedule follows from the raw
profile measurements. -/
noncomputable section
namespace Critical.TwoLoop.Physical
open Shield Shield.Alarm Shield.Alarm.Mass FixedMass PAM4D MeasureTheory Modes Readout Seed Filter Set
open scoped FixedMass InnerProductSpace Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 550000

variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z}
    {β : ℝ} {s : Setup β} {m : Method s} {valid : Course Z m → Prop}
    {v : Visit μ valid} (r : v.Retained) (j : ℕ)




variable {r j} {G : KineticMatrix} {i C D N K δ l u ω a d : ℝ}



namespace Scheme
variable (p : Scheme r G i C D N K δ) (h : Regularity r G C N)

theorem slice (k : ℕ) :
    Icc (p.time k) (p.time (k+1)) ⊆
      Icc (r.logRadius (p.index k)) (r.logRadius (p.index k+1)) :=
  Icc_subset_Icc (p.lo k) (p.hi k)

theorem slices {k : ℕ} {t : ℝ} (ht : t ∈ Icc (p.time k) (p.time (k+1))) :
    ∃ j < p.n, p.index j = p.index k ∧ t ∈ Icc (p.time j) (p.time (j+1)) := by
  by_cases hk : k < p.n
  · exact ⟨k,hk,rfl,ht⟩
  have hn := p.positive
  obtain ⟨he,h₀⟩ := p.frozen k (by omega)
  have h₁ := (p.frozen (k+1) (by omega)).2
  rw [h₀,h₁,Icc_self,mem_singleton_iff] at ht
  subst t
  refine ⟨p.n-1,by omega,he.symm,?_⟩
  rw [Nat.sub_add_cancel hn]
  exact right_mem_Icc.mpr (p.ordered (Nat.sub_le _ _))

theorem node {k : ℕ} : ∃ j ≤ p.n, p.S j = p.S k := by
  by_cases hk : k ≤ p.n
  · exact ⟨k,hk,rfl⟩
  obtain ⟨ha,hb⟩ := p.frozen k (by omega)
  obtain ⟨hc,_⟩ := p.frozen p.n le_rfl
  refine ⟨p.n,le_rfl,?_⟩
  unfold S value
  rw [if_pos (Or.inr le_rfl),if_pos (Or.inr (show p.n ≤ k by omega)),ha,hb,hc]

variable [IsProbabilityMeasure μ]
include h

theorem travel : Profile.Travel p.S p.time p.drift p.n i C N p.l p.u p.ω := by
  have hc := zero_lt_one.trans_le p.unit
  have hn := hc.trans_le p.large
  have hh := mul_nonneg p.power.le (Real.log_nonneg (p.unit.trans p.large))
  have hl := nonneg_of_mul_nonneg_right (hh.trans p.before) p.rate
  have hu := nonneg_of_mul_nonneg_right (hh.trans p.after) p.rate
  refine ⟨hc,hn,p.rate,sub_nonneg.mp hl,sub_nonneg.mp hu,p.length,p.ordered,
    p.start,p.jump_cost,?_,?_⟩
  · intro j _
    have hv := h.regular (p.index j) (p.prior j)
    exact (trace_cont G (F := M r (p.index j)) (fun k => (hv.cont k).1)).mono (p.slice j)
  · intro j hj t ht
    have he := h.regular (p.index j) (p.prior j)
    have ht' := Ioo_subset_Icc_self ht
    obtain ⟨hb,hk,_⟩ := h.bounds _ (p.prior j) _ (p.slice _ ht')
    exact ⟨_,he.kinetic_deriv ⟨(p.lo j).trans_lt ht.1,ht.2.trans_le (p.hi j)⟩ hb,
      (p.fit j hj t ht').derivative_bound hc p.large p.rate hb hk⟩

theorem layer (j : ℕ) :
    Prices r (p.index j) G i D N p.l p.u p.ω (p.time j) (p.time (j+1)) := by
  have hn := (zero_lt_one.trans_le p.unit).trans_le p.large
  have hs := fun t ht => h.bounds _ (p.prior j) t (p.slice _ ht)
  refine ⟨h.regular _ (p.prior j),p.jacobian,p.lo j,p.hi j,p.ordered (Nat.le_succ j),
    fun t ht => (hs t ht).1,
    fun t ht => (hs t ht).2.1.trans (div_le_div_of_nonneg_right p.major hn.le),
    fun t ht => (hs t ht).2.2.trans (mul_le_mul_of_nonneg_right p.major hn.le),?_,?_⟩
  · intro t ht
    obtain ⟨k,hk,he,ht'⟩ := p.slices ht
    have hf := (p.travel h).inside hk ht'
    unfold drift at hf
    rw [he] at hf
    have hb := (hs t ht).1
    have hi := (div_le_iff₀ hb).mp (hs t ht).2.2
    have ha : 0 ≤ Profile.allowance i C := by
      have := zero_lt_one.trans_le p.unit
      unfold Profile.allowance
      positivity
    refine hf.trans ((div_le_iff₀ hn).mpr ?_)
    linarith only [mul_le_mul_of_nonneg_left hi ha,
      mul_le_mul_of_nonneg_right p.reserve (mul_pos hb hn).le]
  · intro t ht
    obtain ⟨k,hk,he,ht'⟩ := p.slices ht
    have hf := p.fit k hk t ht'
    rw [he] at hf
    have hm := mul_le_mul_of_nonneg_right p.major
      (show 0 ≤ Profile.price (B r (p.index j) G t) p.ω p.l p.u t by
        have := p.rate
        have := (hs t ht).1
        unfold Profile.price
        positivity)
    exact ⟨hf.third_fit.trans hm,hf.mass.trans hm,hf.joined_fit.trans hm,hf.product.trans hm⟩

end Scheme
end Critical.TwoLoop.Physical
