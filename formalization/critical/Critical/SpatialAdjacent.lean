import Critical.SpatialCharge

/-! Charge activations at radii up to the averaged threshold. At
larger radii one only needs the geometric estimate, with the
threshold itself replacing the initial time. -/
noncomputable section
namespace Critical.Shield.Spatial
open PAM4D FixedMass MeasureTheory Modes Readout Filter Seed Alarm
open scoped FixedMass InnerProductSpace ComplexConjugate Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

local notation "ν" => (volume : Measure UnitTorus)
variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z}
  {u : UnitTorusL2} {s τ β M A d H ε C : ℝ}

open Trajectory.FirstContact RealAxis RealAxis.HeatSymbol Alarm.Mass Decay
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W₀ : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {B L n w N t : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {i j : ℕ}


open Reset Method.MeanPath
variable {κ η K ρ T : ℝ} {x : UnitTorus} {z : Space Ω} {l : ℕ}

def Quiet (a : Course (Space Ω) m)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (n : ℝ) (j : ℕ) (s κ d : ℝ) (z : Space Ω) (x : UnitTorus) :=
  ∀ l < j, s^2 ≤ a.r.t (l+1) → a.r.t (l+1) ≤ s^2/d →
    MaskPrice ((sheet W a n l).m z) x s κ d

theorem mask_one (m : C(UnitTorus,ℝ)) (x : UnitTorus) (hs : 0 < s) (hk : 0 ≤ κ) :
    MaskPrice m x s κ 1 := fun y _ =>
  Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity))

theorem quiet_one (a : Course (Space Ω) m)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (n : ℝ) (j : ℕ) (z : Space Ω) (x : UnitTorus) (hs : 0 < s) (hk : 0 ≤ κ) :
    Quiet a W n j s κ 1 z x := fun _ _ _ _ => mask_one _ _ hs hk

structure Suitable (s κ : ℝ) : Prop where
  gauge : ∀ x, ∃ k, Gauge (radial x s κ) k ∧ s^2 * (4*k)^2 ≤ 1

theorem suitable : ∃ c : ℝ, 0 < c ∧ ∀ {s κ : ℝ}, 0 < s → 0 ≤ κ → κ ≤ c →
    Suitable s κ := by
  obtain ⟨A,hA,hg⟩ := exists_gauge
  refine ⟨1/(4*(A+1)),by positivity,?_⟩
  intro s κ hs hk hu
  refine ⟨fun x => ⟨_,hg x hs hk,?_⟩⟩
  have he : s^2 * (4*(A*κ/s))^2 = (4*A*κ)^2 := by field_simp; ring
  have h₀ := (le_div_iff₀ (by positivity : 0 < 4*(A+1))).mp hu
  rw [he]
  exact pow_le_one₀ (by positivity) (by nlinarith only [h₀,hk])

theorem segment (h : ∀ i, (a.pre i).ref.D = a.a.D) (p : Schedule W₀ a n M)
    (hj : j ≤ a.r.k) (hi : i ≤ j) (hs : 0 < s) (hu : s ≤ 1)
    (hk : 0 ≤ κ) (he : η ≤ κ/2) (hg : Suitable s κ) (hg' : Suitable s η)
    (ht : 0 < t) (h₀ : ∀ l, i ≤ l → l < j → t ≤ a.r.t (l+1))
    (h₁ : a.r.t j ≤ s^2*n^2)
    (hd : 0 ≤ d)
    (hm : ∀ l, i ≤ l → l < j → MaskPrice ((sheet W₀ a n l).m z) x s κ d)
    (u : UnitTorusDomain) :
    W x s κ ((a.pre j).A z u - (a.pre i).A z u) ≤
      feeFactor q*(q.setup.M*shortCost^2*d*W x s η u)/t := by
  have hn := p.pos
  have hM := q.setup.nonneg
  have hw := W_nn x s η u
  refine interval_charge a.r (fun l => (a.pre l).A z u) hj hi ht
    (by positivity) h₀ ?_
  intro l hl hl'
  have hv := (div_le_iff₀ (sq_pos_of_pos hn)).mpr ((a.r.increasing hl' hj).trans h₁)
  obtain ⟨k,hk₁,hk₂⟩ := hg.gauge x
  obtain ⟨v,hv₁,hv₂⟩ := hg'.gauge x
  rw [single h p]
  exact (W_near (a.r.pos _) hn hM hs hu hk he hk₁ hv₁
    ((mul_le_mul_of_nonneg_right hv (sq_nonneg _)).trans hk₂)
    ((mul_le_mul_of_nonneg_right hv (sq_nonneg _)).trans hv₂)
    _ ((sheet W₀ a n l).range z) hd (hm l hl hl') u).trans_eq (by ring)

def localFee (q : Plan β) := 2*feeFactor q*q.setup.M*shortCost^2

theorem localFee_nn (q : Plan β) : 0 ≤ localFee q := by
  have := feeFactor_pos q
  have := q.setup.nonneg
  unfold localFee
  positivity

theorem adjacent (h : ∀ i, (a.pre i).ref.D = a.a.D) (p : Schedule W₀ a n M)
    (hj : j ≤ a.r.k) (hs : 0 < s) (hu : s ≤ 1) (ht : a.τ ≤ s^2)
    (hk : 0 ≤ κ) (he : η ≤ κ/2) (hg : Suitable s κ) (hg' : Suitable s η)
    (hd : 0 < d) (hd' : d ≤ 1) (hq : Quiet a W₀ n j s κ d z x)
    (u : UnitTorusDomain) :
    W x s κ ((a.pre (lastAt a.r j (s^2*n^2))).A z u -
      (a.pre (lastAt a.r j (s^2))).A z u) ≤
      localFee q*d*(W x s η u /s^2) := by
  let i := lastAt a.r j (s^2)
  let k := lastAt a.r j (s^2*n^2)
  let l := lastAt a.r k (s^2/d)
  have h₀ : s^2 ≤ s^2*n^2 := le_mul_of_one_le_right (sq_nonneg _) (one_le_pow₀ p.one)
  have h₁ : s^2 ≤ s^2/d := (le_div_iff₀ hd).mpr (mul_le_of_le_one_right (sq_nonneg _) hd')
  have hik : i ≤ k := last_mono a.r j ht h₀
  have hil : i ≤ l := Nat.le_findGreatest hik ((at_last j ht).trans h₁)
  have hlk : l ≤ k := last_le _ _ _
  have hkj : k ≤ j := last_le _ _ _
  have hl : a.r.t l ≤ s^2/d := at_last k (ht.trans h₁)
  have hp : a.r.t k ≤ s^2*n^2 := at_last j (ht.trans h₀)
  have hr := segment h p (hkj.trans hj) hlk hs hu hk he hg hg'
    (by positivity : 0 < s^2/d) (fun v hv hv' => (last_lt (Nat.lt_succ_of_le hv) hv').le)
    hp zero_le_one (fun _ _ _ => mask_one _ x hs hk) (z := z) u
  have hn := segment h p (hlk.trans (hkj.trans hj)) hil hs hu hk he hg hg'
    (sq_pos_of_pos hs)
    (fun v hv hv' => (last_lt (Nat.lt_succ_of_le hv) (hv'.trans_le (hlk.trans hkj))).le)
    ((a.r.increasing hlk (hkj.trans hj)).trans hp) hd.le
    (fun v hv hv' => hq v (hv'.trans_le (hlk.trans hkj))
      (last_lt (Nat.lt_succ_of_le hv) (hv'.trans_le (hlk.trans hkj))).le
      ((a.r.increasing hv' (hlk.trans (hkj.trans hj))).trans hl)) u
  exact (W_triangle _ _ _ _ ((a.pre l).A z u) _).trans
    ((add_le_add hr hn).trans_eq (by unfold localFee; field_simp; ring))

end Critical.Shield.Spatial
