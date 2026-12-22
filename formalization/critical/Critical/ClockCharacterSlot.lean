import Critical.ClockCharacterBounds

/-! Exploit the ordinary slots still present in the rare insertion to pay for normalization by two powers of the variance. -/
noncomputable section
namespace Critical.TwoLoop.Physical.Character
open Shield Shield.Alarm Shield.Alarm.Mass FixedMass PAM4D MeasureTheory Modes Readout Seed Filter Set
open Shield.Alarm.Mass.Force ShortTest Function
open scoped FixedMass InnerProductSpace Topology ComplexConjugate Classical
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
set_option maxHeartbeats 190000


open Quadrature Return.Difference

variable {G : KineticMatrix} {k : Grid 4} {x : ℝ}


variable {n : ℕ} {a K J b H : ℝ} {Y F : Ends (Fin n) → ℂ}
local notation "w" => Real.exp x


theorem price_uniform {R : ℝ} {α l : ℕ} (hK : 0 ≤ K) (hH : 0 ≤ H)
    (ha : 0 < a) (hR : 0 < R) (hα : α+6 ≤ l) (hl : l ≤ 3840) :
    ∀ᶠ N in atTop, ∀ {x : ℝ} {Y : Ends (Fin n) → ℂ},
      Spread a (Real.exp x) K Y → Height x (H*tiny N^l) Y → Bounds Y x (tiny N^α/R) := by
  obtain ⟨J,hj⟩ := spatial_cost (by positivity : 0 < a/769/2/64/16)
  have hJ := hj.bound
  have hc : 0 ≤ fee (a/769) J := fee_nonneg hJ
  filter_upwards [tiny_margins (R*fee (a/769) J*(H+K)),eventually_ge_atTop (1:ℝ)] with N hp hn
  intro x Y h hB
  have ht := tiny_pos (zero_lt_one.trans_le hn)
  have ht' := tiny_small hn
  have hg := h.refine_bound (by positivity : 0 < tiny N^5) hB
  refine ⟨a/769,_,J,by positivity,by positivity,hJ,hg,hj,?_⟩
  rw [← pow_mul]
  have h₀ : (tiny N^5)⁻¹ * (H*tiny N^l) ≤ H*tiny N^(α+1) := by
    rw [inv_mul_le_iff₀ (by positivity)]
    calc
      _ ≤ H*tiny N^((α+1)+5) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one ht.le ht' (by omega)) hH
      _ = _ := by rw [pow_add]; ring
  have h₁ : tiny N^(5*768)*K ≤ K*tiny N^(α+1) := by
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one ht.le ht' (by omega)) hK
  refine (mul_le_mul_of_nonneg_left (add_le_add h₀ h₁) hc).trans ?_
  rw [le_div_iff₀ hR,pow_succ]
  linarith only [mul_le_mul_of_nonneg_right hp (pow_nonneg ht.le α),pow_nonneg ht.le α]

variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z} [IsProbabilityMeasure μ]
  {V D : Z → UnitTorusOperator} {N : ℝ}

theorem one_height (hn : 0 < n) (h : SlotBound μ V x n (slotSize N)) :
    Height x (cumulantWeightSum (Fin n)*tiny N^(255*n)) (tensor (I := Fin n) μ V x) := by
  let i : Fin n := ⟨0,hn⟩
  have hp := h.production h i
  have he : vary V V i = fun _ : Fin n => V := by funext j; simp [vary]
  rw [he,← pow_succ',Nat.sub_add_cancel hn,slotSize,← pow_mul] at hp
  exact hp

theorem jump_height (hn : 0 < n) (ht : 1 ≤ N)
    (h : SlotBound μ V x n (slotSize N)) (d : SlotBound μ D x n (slotSize N))
    (hd : Changes μ D V x n (N^(-6:ℝ))) :
    Height (n := n) x (replaceCost n 1 1*tiny N^(3072+255*(n-1)))
      (fun z => tensor μ D x z - tensor μ V x z) := by
  have hp := zero_lt_one.trans_le ht
  have hu := tiny_pos hp
  rw [← tiny_3072 hp] at hd
  have hh := h.difference d.meas hn (by positivity : 0 ≤ tiny N^3072)
    (pow_le_pow_of_le_one hu.le (tiny_small ht) (by decide : (255:ℕ) ≤ 3072)) hd
  unfold replaceCost slotSize at hh
  unfold replaceCost
  rw [pow_add,pow_mul,one_pow,one_mul,mul_one,mul_assoc]
  exact hh

def chargeFee (N : ℝ) := 1/(1000000*N^6)

theorem chargeFee_nonneg (hN : 0 < N) : 0 ≤ chargeFee N := by unfold chargeFee; positivity

theorem weighted_eventually (hK : 0 ≤ K) (ha : 0 < a) (hn : 2 ≤ n) (hu : n ≤ 3) :
    ∀ᶠ N in atTop, ∀ {x : ℝ} {V D : Z → UnitTorusOperator},
      Spread a (Real.exp x) K (tensor (I := Fin n) μ V x) →
      Spread a (Real.exp x) K (tensor (I := Fin n) μ D x) →
      SlotBound μ V x n (slotSize N) → SlotBound μ D x n (slotSize N) →
      Changes μ D V x n (N^(-6:ℝ)) →
      Bounds (tensor (I := Fin n) μ V x) x (tiny N^(512*(n-2))) ∧
      Bounds (fun z => tensor (I := Fin n) μ D x z-tensor μ V x z) x (chargeFee N) := by
  have hp := price_uniform (n:=n) hK (cumulantWeightSum_nonneg (Fin n)) ha zero_lt_one
    (by omega : 512*(n-2)+6 ≤ 255*n) (by omega)
  have hh := price_uniform (n:=n) (add_nonneg hK hK)
    (replaceCost_nonneg n zero_le_one zero_le_one) ha (by norm_num : (0:ℝ) < 1000000)
    (by omega : 3072+6 ≤ 3072+255*(n-1)) (by omega)
  filter_upwards [hp,hh,eventually_ge_atTop (1:ℝ)] with N hp hh hN
  intro x V D hV hD hv hd h
  have hi := hp hV (one_height (by omega) hv)
  have hj := hh (hD.diff hV) (jump_height (by omega) hN hv hd h)
  rw [div_one] at hi
  have hfee : tiny N^3072/1000000 = chargeFee N := by
    rw [show 3072 = 512*6 by decide,pow_mul,tiny_512 (zero_lt_one.trans_le hN),inv_pow,chargeFee]
    simp only [one_div,mul_inv,div_eq_mul_inv,mul_comm,one_mul]
  rw [hfee] at hj
  exact ⟨hi,hj⟩

end Critical.TwoLoop.Physical.Character
