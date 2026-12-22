import Critical.ClockProfileAlpha

/-! The same two-loop budget pays for the initial scalar test. -/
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



variable {b z η α₀ e τ t : ℝ}


theorem price_budget (hc : 8 ≤ C) (hD : C*Profile.allowance i C ≤ D)
    (hi : i ≤ 1) (h : Profile.Control i D N K) :
    6144*(36*C^2*D) ≤ K := by
  have hc' : 0 < C := by linarith only [hc]
  have hd := zero_lt_one.trans_le h.unit
  have hk := hd.trans_le h.limit
  have h₁ : 128*C ≤ D := by
    refine le_trans ?_ hD
    rw [Profile.allowance,mul_comm 128]
    refine mul_le_mul_of_nonneg_left ?_ hc'.le
    have hu := mul_le_mul (pow_le_pow_left₀ (by norm_num) hc 2)
      (show 4 ≤ (i^2+2*C)*4+4 by linarith only [hc,sq_nonneg i]) (by norm_num)
      (sq_nonneg _)
    linarith only [hu,hc]
  have hh := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h₁ 2) hd.le
  linarith only [hh,h.second,mul_le_mul_of_nonneg_right hi hk.le,sq_nonneg D,hd,
    pow_nonneg hd.le 3]

theorem backward_price (hc : 8 ≤ C) (hu : 1 ≤ C) (hD : C ≤ D) (hn : C ≤ N)
    (hi : i ≤ 1) (h : Profile.Control i D N K) (hr : C*Profile.allowance i C ≤ D)
    (hw : ω ≤ 1) (hd : δ ≤ 1)
    (hl : δ*Real.log N ≤ ω*(t-l)) (hr' : δ*Real.log N ≤ ω*(u-t))
    (hb : 0 < b) (hb' : b ≤ C/N) (hz : |z| ≤ D)
    (hη : 0 ≤ η) (hη' : η ≤ 1/N)
    (hm : |α₀ - (-i + b*integratedAlpha i z)| ≤ C*Profile.price b ω l u t)
    {q : ℝ} (hq : 1/N ≤ q) :
    |Real.exp η*α₀+i| * b ≤ q*(K*N^(-δ))/6144 := by
  have hp := zero_lt_one.trans_le hu
  have hN := hp.trans_le hn
  have hp' := hp.trans_le hD
  have hq' := (show 0 < 1/N by positivity).trans_le hq
  have hτ : 1/N ≤ N^(-δ) := by
    simpa only [one_div,Real.rpow_neg_one] using
      Real.rpow_le_rpow_of_exponent_le (hu.trans hn) (neg_le_neg hd)
  have he := price_at hw (hu.trans hn) hu hn hb hb' hd hl hr'
  have hu' : η ≤ 1/2 :=
    hη'.trans (one_div_le_one_div_of_le (by norm_num) (by linarith only [hc,hn]))
  have h₀ : b ≤ C*N^(-δ) := by
    rw [div_eq_mul_one_div] at hb'
    exact hb'.trans (mul_le_mul_of_nonneg_left hτ hp.le)
  have ha := alpha_error h.positive hi hu hD hz hb h₀ he hm
  have hh := alpha_price hu h.unit h.positive hi hη hu' (hη'.trans hτ) ha
  have hs := price_budget hc hr hi h
  have hv := mul_le_mul hh hb' hb.le ((abs_nonneg _).trans hh)
  refine hv.trans ?_
  calc
    _ = (1/N)*((6144*(36*C^2*D))*N^(-δ))/6144 := by ring
    _ ≤ _ := by gcongr

namespace Scheme
variable [IsProbabilityMeasure μ] (p : Scheme r G i C D N K δ)

theorem backward (h : Regularity r G C N)
    (hc : 8 ≤ C) (hi : i ≤ 1) (hw : p.ω ≤ 1) (hd : δ ≤ 1)
    (hη : radiusTime (p.time 0) ≤ 1/N)
    {q : ℝ} (hq : 1/N ≤ q) :
    let b := B r (p.index 0) G (p.time 0)
    |Real.exp (radiusTime (p.time 0))*α r (p.index 0) G (p.time 0) + i| * b ≤
      q*(K*N^(-δ))/6144 := by
  let t := p.time 0
  let j := p.index 0
  have ht := left_mem_Icc.mpr (p.ordered (Nat.le_succ 0))
  obtain ⟨hb,hb',_⟩ := h.bounds _ (p.prior 0) t (p.slice _ ht)
  have hz : |T r j G t / B r j G t| ≤ D := by
    rw [abs_div,abs_of_pos hb,div_le_iff₀ hb]
    exact (p.layer h 0).kin _ ht
  have hr := p.after.trans (mul_le_mul_of_nonneg_left
    (sub_le_sub_left (p.ordered (Nat.zero_le p.n)) p.u) p.rate.le)
  exact backward_price hc p.unit p.major p.large hi p.ctrl p.reserve hw hd p.before hr
    hb hb' hz (pos _).le hη (p.fit 0 p.positive _ ht).mass hq

end Scheme

end Critical.TwoLoop.Physical
