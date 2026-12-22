import Critical.ClockBinaryLeg

/-! Birth and insertion costs for the mixed covariance, including its normalization by the empirical variance. -/
noncomputable section
namespace Critical.TwoLoop.Physical
open Shield Shield.Alarm Shield.Alarm.Mass FixedMass PAM4D MeasureTheory Modes Readout Seed Filter Set
open scoped FixedMass InnerProductSpace Topology ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 550000

variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z}
    {β : ℝ} {s : Setup β} {m : Method s} {valid : Course Z m → Prop}
    {v : Visit μ valid} (r : v.Retained) (j : ℕ)

variable {r j} {G : KineticMatrix} {i C D N K δ l u ω a d : ℝ}

open Return.Difference

variable {t : ℝ}


namespace Character
open Quadrature Shield.Method


open Shield.Alarm.Mass.Force
variable [IsProbabilityMeasure μ]


namespace Diagonal


def raw (μ : Measure Z) (V : Z → UnitTorusOperator) (G : KineticMatrix) (x : ℝ) (k : Grid 4) :=
  Stable.damp G k x/(1+axisValue G k)*difference μ V k / radiusTime x

theorem formula (hi : Inputs (r.field j t) (r.velocity j t) v.p.a t)
    (hs : Stationary μ (r.field j t) t) (hp : 0 < r.profile j t) (G : KineticMatrix) (k : Grid 4) :
    along r G k j t = leg G (shift r j t) t (B r j G t) k -
      raw μ (r.field j t) G t k / r.profile j t := by
  rw [along,Stable.seminorm,defect,actual hi hs]
  unfold leg raw difference
  rw [show Force.PairHeat.charge μ (r.field j t) = r.profile j t from rfl]
  have he (f g a b c : ℝ) (hp : 0 < c) :
      a*(f/c-g)/b/(1+axisValue G k) = a/(1+axisValue G k)*(1-g)/b -
        a/(1+axisValue G k)*(c-f)/b/c := by
    rw [show (c-f) = (1-f/c)*c by rw [sub_mul,one_mul,div_mul_cancel₀ _ hp.ne'],
      ← mul_assoc, mul_div_right_comm _ c b,mul_div_cancel_right₀ _ hp.ne']
    ring
  exact he _ _ _ _ _ hp


theorem birth {A : ℝ} (hn : 0 < N) (hG : matrixCube G (1/8))
    (hD : ∀ i l, |shift r 0 t i l| ≤ 2) (hb : |B r 0 G t| ≤ 2)
    (hp : (1/2)/N ≤ r.profile 0 t)
    (hi : Inputs (r.field 0 t) (r.velocity 0 t) v.p.a t)
    (hs : Stationary μ (r.field 0 t) t) (hr : Mean.Preserves (r.field 0 t))
    (h : Bounds (tensor (I := Fin 2) μ (r.field 0 t) t) t (A/N)) (k : Grid 4) :
    |along r G k 0 t| ≤ 42 + 2*A := by
  have hp' : 0 < r.profile 0 t := lt_of_lt_of_le (by positivity) hp
  have h₁ := leg_bound hG zero_le_two hD hb k t
  have h₂ : |raw μ (r.field 0 t) G t k| ≤ A/N := by
    have hh := angular h hG k
    have hk : 0 ≤ axisValue G k := form_nonneg hG _
    have hd : 0 ≤ Stable.damp G k t := (Real.exp_pos _).le
    rw [projected hi hr,Complex.norm_real,Real.norm_eq_abs] at hh
    rw [raw,abs_div,abs_of_pos (Mass.pos _),abs_mul,
      abs_of_nonneg (by positivity : 0 ≤ Stable.damp G k t/(1+axisValue G k)),div_le_iff₀ (Mass.pos _)]
    exact hh.trans_eq (mul_comm _ _)
  rw [formula hi hs hp']
  exact (abs_sub _ _).trans (add_le_add (by linarith only [h₁]) (birth_div hn hp h₂))

theorem jump (hN : 10000000000000 ≤ N) (hG : matrixCube G (1/8)) (hg : 1/2 ≤ Real.sqrt G.det)
    (hp : (1/2)/N ≤ r.profile j t) (hq : (1/2)/N ≤ r.profile (j+1) t)
    (hD : ∀ i l, |shift r j t i l-shift r (j+1) t i l| ≤ 2/N^5)
    (hi : Inputs (r.field j t) (r.velocity j t) v.p.a t)
    (hi' : Inputs (r.field (j+1) t) (r.velocity (j+1) t) v.p.a t)
    (hs : Stationary μ (r.field j t) t) (hs' : Stationary μ (r.field (j+1) t) t)
    (hr : Mean.Preserves (r.field j t)) (hr' : Mean.Preserves (r.field (j+1) t))
    (hb : Bounds (tensor (I := Fin 2) μ (r.field j t) t) t 1)
    (hf : Bounds (fun z => tensor (I := Fin 2) μ (r.field j t) t z -
      tensor μ (r.field (j+1) t) t z) t (chargeFee N)) (k : Grid 4) :
    |along r G k j t-along r G k (j+1) t| ≤ modeFee N := by
  have h₀ := Projection.pair_charge hi hi' hf.mass
  have hn : 0 < N := by linarith only [hN]
  have hn' : 1 ≤ N := by linarith only [hN]
  have hg' : 0 < Real.sqrt G.det := by linarith only [hg]
  have hp' : 0 < r.profile j t := lt_of_lt_of_le (by positivity) hp
  have hq' : 0 < r.profile (j+1) t := lt_of_lt_of_le (by positivity) hq
  have hd : 0 ≤ 2/N^5 := by positivity
  have hm : |B r j G t-B r (j+1) G t| ≤ 2/N^5 := by
    rw [B,B,← sub_div,abs_div,abs_of_pos hg',div_le_iff₀ hg']
    refine h₀.trans ?_
    unfold chargeFee
    rw [div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) (by positivity)]
    have he : 1 ≤ 2*Real.sqrt G.det := by linarith only [hg]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right he (by positivity))
    rw [one_mul,one_mul,pow_succ N 5]
    linarith only [mul_le_mul_of_nonneg_right hn' (show 0 ≤ N^5 by positivity),
      show 0 ≤ N^5 by positivity]
  have hk : 0 ≤ axisValue G k := form_nonneg hG _
  obtain ⟨h₁,h₂⟩ := project (show 0 ≤ Stable.damp G k t/(1+axisValue G k) from
    div_nonneg (Real.exp_pos _).le (by positivity)) (flip_cont t k) (hi.tensor_cont μ)
    (hi'.tensor_cont μ) (projected hi hr k) (projected hi' hr' k) (angular hb hG k) (angular hf hG k)
  rw [formula hi hs hp',formula hi' hs' hq']
  exact pay hN (K:=21) (by norm_num) (leg_change hG hd hD hm k t)
    (Character.normalized hn' hp hq h₀ h₁ h₂)

end Diagonal
end Character
end Critical.TwoLoop.Physical
