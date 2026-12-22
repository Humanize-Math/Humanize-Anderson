import Critical.ClockMeshSlice

/-! Build the actual run on the chosen closed interval, retaining
precisely its intermediate mesh faces. -/
noncomputable section
namespace Critical.TwoLoop.Physical
open Shield Shield.Alarm Shield.Alarm.Mass FixedMass PAM4D MeasureTheory Modes Readout Seed Filter Set
open scoped FixedMass InnerProductSpace Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 320000

variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z}
    {β : ℝ} {s : Setup β} {m : Method s} {valid : Course Z m → Prop}
    {v : Visit μ valid} (r : v.Retained) (j : ℕ)




variable {r j} {G : KineticMatrix} {i C D N K δ l u ω a d : ℝ}



variable {n : ℕ} {index : ℕ → ℕ} {time : ℕ → ℝ}



structure TrimBudget (i C D N K δ : ℝ) : Prop where
  ctrl : Profile.Control i D N K
  small : K*N^(-δ) ≤ 1
  unit : 1 ≤ C
  major : C ≤ D
  large : C ≤ N
  reserve : C*Profile.allowance i C ≤ D
  power : 0 < δ
  cutoff : δ ≤ 1

theorem TrimBudget.cut (h : TrimBudget i C D N K δ)
    (hj : 0 < Real.sqrt G.det) (hG : matrixCube G (1/8))
    (hω : 0 < ω) (hb : δ*Real.log N ≤ ω*(a-l)) (hf : δ*Real.log N ≤ ω*(u-d))
    (h₀ : r.logRadius 0 ≤ a) (ha : a ≤ d) (hd : d ≤ r.logRadius (r.k+1))
    (hL : d-a ≤ 4*N) (hn : (r.k:ℝ)+1 ≤ D*N) :
    ∃ p : Trim r G i C D N K δ, p.l = l ∧ p.u = u ∧ p.ω = ω ∧
      p.time 0 = a ∧ p.time p.n = d := by
  obtain ⟨b⟩ := MeshSlice.exists_slice r.ordered h₀ ha hd
  have hc : (b.n:ℝ) ≤ D*N := le_trans (by exact_mod_cast b.size : (b.n:ℝ) ≤ r.k+1) hn
  let p : Trim r G i C D N K δ :=
    ⟨h.ctrl,h.small,h.unit,h.major,h.large,h.reserve,hj,b.n,b.positive,l,u,ω,hω,
      b.time,b.ordered,by rwa [b.start],by rwa [b.stop],h.power,by rwa [b.stop,b.start],
      b.index,b.prior,b.frozen,b.lo,b.hi,h.cutoff,hG,hc,b.join⟩
  exact ⟨p,rfl,rfl,rfl,b.start,b.stop⟩

theorem eventual_budget {i C D K δ : ℝ} (hi : 0 < i)
    (hc : 1 ≤ C) (hD : C ≤ D) (hR : C*Profile.allowance i C ≤ D)
    (hi' : 16*i ≤ D) (hK : D ≤ K) (h₁ : 9*D ≤ 4*i*K)
    (h₂ : 2*D+9*D^2+60*D^3 ≤ 2*i*K) (hd : 0 < δ) (hd' : δ ≤ 1) :
    ∀ᶠ N in atTop, TrimBudget i C D N K δ := by
  have ht := (tendsto_rpow_neg_atTop hd).const_mul K
  rw [mul_zero] at ht
  filter_upwards [eventually_ge_atTop (4*D^2),eventually_ge_atTop C,
    ht.eventually (ge_mem_nhds zero_lt_one)] with N hN hN' hs
  exact ⟨⟨hi,hc.trans hD,hi',hN,hK,h₁,h₂⟩,hs,hc,hD,hN',hR,hd,hd'⟩

end Critical.TwoLoop.Physical
