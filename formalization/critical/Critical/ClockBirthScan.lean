import Critical.ClockBirthValue

/-! The two microscopic moment bounds fit the left part of the exponential weight. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology ShortTest ShortAt Set
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 540000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {β B L J : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {rates : Contact.Rates} {e : TailRange}

open Alarm.Mass Alarm.Mass.Force
open OffBall.Source.Scan

variable {scope : Course (Space Ω) m → Prop}

variable {v : ℕ → Visit (law P : Measure (Space Ω)) scope}
local notation "μ₀" => (law P : Measure (Space Ω))

open TwoLoop.Physical.Character
variable {b : Visit (law P : Measure (Space Ω)) scope}

variable {r : b.Retained} {j : ℕ} {t : ℝ}


open TwoLoop.Physical TwoLoop.Quadrature TwoLoop.Return.Difference

open TwoLoop.Physical.Backward

variable {N δ : ℝ}

theorem birth_weight {ω C l u t A H M η D : ℝ}
    (hδ : 0 < δ) (hN : 1 ≤ N) (hu : M ≤ 2*N) (hl : 0 < M) (hA : 0 ≤ A) (hH : 0 ≤ H)
    (hsize : 3200*(4000000000000+2*A+4*H*2^δ) ≤ N^δ)
    (hc : 0 ≤ C) (hω : 0 < ω) (hb : 1 ≤ C*ω) (ht : 2*δ*Real.log N ≤ ω*(l-t))
    (he : 0 ≤ η) (hd : C/3200 ≤ D) :
    4000000000000+2*A+4*H*M^δ ≤ D*Stable.weight η ω l u t := by
  have hp := zero_lt_one.trans_le hN
  have hx := Real.one_le_rpow hN hδ.le
  have hM : M^δ ≤ 2^δ*N^δ := by
    rw [← Real.mul_rpow (by norm_num) hp.le]
    exact Real.rpow_le_rpow hl.le hu hδ.le
  have hs : N^δ * N^δ ≤ Real.exp (-ω*(t-l)) := by
    rw [Real.rpow_def_of_pos hp,←Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith only [ht])
  have hD : 1/3200 ≤ D*ω := by linarith only [hb,mul_le_mul_of_nonneg_right hd hω.le]
  have hs' := mul_le_mul hD hs (by positivity) (by linarith only [hD])
  have hD' : 0 ≤ D := by linarith only [hc,hd]
  refine le_trans (b := D*ω*Real.exp (-ω*(t-l))) ?_ ?_
  · linarith only [mul_le_mul_of_nonneg_right hsize (show 0 ≤ N^δ by positivity),
      mul_le_mul_of_nonneg_left hM hH,mul_le_mul_of_nonneg_left hx hA,hx,hs']
  · rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left ((le_add_of_nonneg_left he).trans
      (le_add_of_nonneg_right (by positivity))) hD'

theorem PeelControl.first_radius (h : PeelControl W φ q m L B J rates e) (hb : 0 < B)
    (d : Family m) (hδ : 0 < δ) :
    ∀ᶠ N in atTop, ∀ b : Visit (law P : Measure (Space Ω)) scope,
      N ≤ b.p.i.length → b.p.i.length ≤ 2*N →
      ObservedRecord W φ q m L B J rates b.p b.j →
      ∀ {C D K : ℝ} {G : KineticMatrix} {r : b.Retained} (p : Trim r G κ C D N K δ),
        256 ≤ C → 2*(|rates.L| *(2*Real.pi)^2) ≤ C → capAmount rates φ β J ≤ C/2*p.ω →
        (∀ i j, G i j = G j i) → matrixCube G (1/32) →
        2*δ*Real.log N ≤ p.ω*(p.l-r.logRadius 0) →
        ∀ k, let t := r.logRadius 0
         |Stable.pairValue r G k 0 t| ≤ C/1600/2 * Stable.weight (1/(N^(1/16:ℝ))^23) p.ω p.l p.u t ∧
         (∀ i j, |Stable.axisValueAt r G (direction i j) k 0 t| ≤
          C/1600/2 * Stable.weight (1/(N^(1/16:ℝ))^23) p.ω p.l p.u t) ∧
         |Stable.thirdValue r G k 0 t| ≤ C/40/2 * Stable.weight (modeFloor N) p.ω p.l p.u t := by
  obtain ⟨A,hA,hp⟩ := birth_pair (scope:=scope) W φ m L J d hb
  obtain ⟨H,hH,hh⟩ := h.birth_third (scope:=scope) hb d hδ
  obtain ⟨X,hX⟩ := eventually_atTop.mp hp
  obtain ⟨Y,hY⟩ := eventually_atTop.mp hh
  filter_upwards [h.directional_length (scope:=scope) d,h.profile_uniform (scope:=scope) hb d,
    eventually_ge_atTop (1:ℝ),eventually_ge_atTop X,eventually_ge_atTop Y,
    (tendsto_rpow_atTop hδ).eventually (eventually_ge_atTop (3200*(4000000000000+2*A+4*H*2^δ)))]
      with N hp hr hN hX' hY' hsize
  change 3200*(4000000000000+2*A+4*H*2^δ) ≤ N^δ at hsize
  obtain ⟨c,hc,hn,_,hd⟩ := hp
  intro b hl hu hv C D K G r p hC hk hcap hs hG hf k t
  have he := hv.1.origin
  have hg := abs_le.mp (TwoLoop.Return.det_control (by norm_num) le_rfl hG)
  have hc' : 8 ≤ C := by linarith only [hC]
  have hc₀ : 1 ≤ c := by linarith only [hc]
  have hjac : 1/2 ≤ Real.sqrt G.det := by linarith only [hg]
  have hjac' : Real.sqrt G.det ≤ 2 := by linarith only [hg]
  have hj := Nat.zero_le r.k
  have hx : t ∈ Icc (r.logRadius 0) (r.logRadius (0+1)) := left_mem_Icc.mpr (r.ordered _ hj)
  have ht := (OffBall.Source.interval m r hj hx).2.trans
    (b.p.r.unit _ ((hj.trans r.prior).trans_lt b.inside))
  have hD : ∀ i j, |TwoLoop.Physical.shift r 0 t i j| ≤ 2 := by
    intro i j
    refine (shift_size (even_mode he hj hx) (hd b hl hv r 0 hj t hx) i j).trans ?_
    exact div_le_self (by norm_num) (one_le_pow₀ hc₀)
  obtain ⟨hy,hy'⟩ := hr b hl hv r _ hj t hx
  have hN' := zero_lt_one.trans_le hN
  obtain ⟨hb₀,hb₁,hb₂⟩ := running_bounds hN' hl hu hc' hk hjac hjac' hy hy'
  have hb' := power_ranges hc₀ hn (control_power p.ctrl p.unit p.reserve hc₀ hn) hb₁ hb₂
  have hb'' : |TwoLoop.Physical.B r 0 G t| ≤ 2 := by
    rw [TwoLoop.Physical.B,abs_of_pos hb₀]
    exact hb'.1.trans ((div_le_self (by norm_num) (one_le_pow₀ hc₀)).trans one_le_two)
  have hM := hN'.trans_le hl
  obtain ⟨h₁,h₂,h₃⟩ := birth_values p.cube hs ht hD hb'' hM hy
    (r.inputs he hj hx) (r.stationary he d.moving hj hx) (even_covariance he hj hx)
    (hX _ (hX'.trans hl) b rfl hv.1 r) (hY _ (hY'.trans hl) b rfl hv r) k
  have hw : 1 ≤ C*p.ω := by
    unfold capAmount at hcap
    linarith only [hcap,abs_nonneg (rates.height φ β J)]
  have hw' {η D : ℝ} := birth_weight (η:=η) (D:=D) (u:=p.u) hδ hN hu hM hA hH hsize
    (zero_le_one.trans p.unit) p.rate hw hf
  have hpr := hw' (show 0 ≤ 1/(N^(1/16:ℝ))^23 by positivity)
    (show C/3200 ≤ C/1600/2 by linarith)
  have htr := hw' (show 0 ≤ modeFloor N by unfold modeFloor; positivity)
    (show C/3200 ≤ C/40/2 by linarith only [hC])
  have hxH : 0 ≤ H*b.p.i.length^δ := by positivity
  exact ⟨h₁.trans (by linarith only [hpr,hxH]),fun i j => (h₂ i j).trans
    (by linarith only [hpr,hxH]),h₃.trans (by linarith only [htr,hA])⟩

end Critical.Shield.Method
