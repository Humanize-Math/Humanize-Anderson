import Critical.ClockTreeLoad

/-! Retaining almost all of the unweighted power after passing to polynomial moments. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology ShortTest ShortAt Set
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 260000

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

variable {N δ : ℝ}




open WickPrefix






namespace Angular
open Alarm.Mass.Force.Mean PairPath

theorem raw_pay {M a J : ℝ} {n : ℕ} (hm : 0 ≤ M) (ha : 0 < a) (hj : SpatialCost (a/16) J)
    (hn : 0 < n) (hu : n ≤ 4) :
    ∀ᶠ N in atTop, ∀ {V D : Space Ω → UnitTorusOperator} {s : RealAxis.HeatSymbol} {x : ℝ},
      Inputs V D s x → Stationary μ₀ V x →
      Spread a (Real.exp x) M (tensor (I := Fin n) μ₀ V x) →
      ∀ {u : ℕ}, u ≤ 2000 →
      Force.cost 0 x (tensor (I := Fin n) μ₀ V x) ≤ tiny N^(u+2) →
      ∀ o : Order n, fullCost μ₀ V x o ≤ tiny N^u := by
  let c := a/1024/2049
  let H := M*(1+J)^7
  let A := polyFee (1024*c)
  have hc : 0 < c := by unfold c; positivity
  have hh : 0 ≤ H := by unfold H; have := hj.bound; positivity
  have hA : 0 ≤ A := by unfold A polyFee; positivity
  filter_upwards [tiny_margins (A*(1+H)),eventually_ge_atTop (1:ℝ)] with N hp hN
  intro V D s x hi hs he u hu' ht o
  have hm' := tiny_pos (zero_lt_one.trans_le hN)
  have hg := hi.tensor_cont (I:=Fin n) μ₀
  have h₀ : Force.cost (a/1024) x (tensor (I:=Fin n) μ₀ V x) ≤ H :=
    he.cost_bound ha hm hu hn hj hg (hs n)
  have ht' : Force.cost c x (tensor (I:=Fin n) μ₀ V x) ≤ tiny N^(u+1)*(1+H) := by
    refine (TreeMoment.interpolate hg hm').trans ?_
    have hl := pow_le_pow_of_le_one hm'.le (tiny_small hN) (show u+1 ≤ 2048 by omega)
    rw [mul_add,mul_one]
    refine add_le_add ((mul_le_mul_of_nonneg_left ht (by positivity)).trans_eq ?_)
      ((mul_le_mul_of_nonneg_left h₀ (by positivity)).trans (mul_le_mul_of_nonneg_right hl hh))
    rw [show u+2 = u+1+1 from rfl,pow_succ]
    field_simp
  refine (raw_exp o hg (station hs) x hc).trans ((mul_le_mul_of_nonneg_left ht' hA).trans ?_)
  rw [pow_succ]
  linarith only [mul_le_mul_of_nonneg_right hp (pow_nonneg hm'.le u),pow_nonneg hm'.le u]

theorem raw_bound (h : PeelControl W φ q m L B J rates e)
    (hb : 0 < B) (d : Family m) {n u : ℕ} (hn : 0 < n) (hu : n ≤ 4)
    (hu' : u ≤ 2000)
    (hbare : ∀ {N x b y : ℝ} {V : Space Ω → UnitTorusOperator},
      0 < N → BareCosts μ₀ V x b N y →
      Force.cost 0 x (tensor (I:=Fin n) μ₀ V x) ≤ tiny N^(u+2)) :
    ∀ᶠ N in atTop, ∀ b : Visit (law P : Measure (Space Ω)) scope,
      b.p.i.length = N → ObservedRecord W φ q m L B J rates b.p b.j →
      ∀ r : b.Retained, ∀ j ≤ r.k, ∀ x ∈ Icc (r.logRadius j) (r.logRadius (j+1)),
        ∀ o : Order n, fullCost μ₀ (r.field j x) x o ≤ tiny N^u := by
  have hz : 0 < min e.z 1 := lt_min e.top zero_lt_one
  obtain ⟨D,C,A,a,γ,_,hC,_,ha,_,hp⟩ := Visit.Retained.slot_prices W φ m (L+1) B
    d.profiles hz (half_pos e.rate) hn hu
  obtain ⟨U,hU⟩ := spatial_cost (show 0 < a/16 by positivity)
  filter_upwards [h.slot_windows (scope:=scope),hp,h.bare_uniform (scope:=scope) hb d,
    raw_pay (P:=P) hC ha hU hn hu] with N hs hp hw h₀
  intro b hN hv r j hj x hx
  subst N
  have ho := hv.1.origin
  exact h₀ (r.inputs ho hj hx) (r.stationary ho d.moving hj hx)
    ((hp r ho rfl (hs b rfl hv r)).kernel j hj x hx) hu'
    (hbare b.p.i.length_pos (hw b le_rfl hv r j hj x hx))

end Angular
end Critical.Shield.Method

