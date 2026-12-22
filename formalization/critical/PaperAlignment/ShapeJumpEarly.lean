import PaperAlignment.ShapeMovedHigh
import Critical.TransitArcGreenInitial
import Critical.AnnulusFrozenInflation
import Critical.AnnulusEvenMany

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body TwoLoop.Return.FinitePart
open scoped FixedMass NNReal InnerProductSpace
local instance shapeJumpEarlyOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 620000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ ψ : UnitTorusMollifier}
  {β N B : ℝ} {q : Plan β} {m : Method q.setup}
local notation "State" => Trajectory.Body


namespace ShapeGauges
open MeanPath VaryMatrix Gauge
local notation "Input" => ℝ × State × State
local notation "Shape" => Set.Icc (0:ℝ) 1
variable {A : ℝ} {w u : Input} {j : ℕ}
  {F : ShapeGauges W φ ψ m B A} {r₀ r₁ : Shape} {rₐ rᵦ : ℕ → Shape}
  {a b : ℕ → Input} {θ : ℕ → ℝ} {v : Input}

open Tangent Gauge.Shot
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)
variable {y : ℝ} (p : (F.pinned r₀).Shot y)

local notation "k₀" => F.grid.firstFace y
local notation "Op" => UnitTorusOperator
variable (h : (F.pinned r₀).Room w) (hw : ∀ᶠ u in 𝓝 w, (F.pinned r₀).Room u)
local notation "c₀" => h.contact p.bound p.arc
local notation "E₀" => h.safe (k₀)

open Lifts (MatrixData)
local notation "Bloc" => Tangent.Match.Velocity MatrixData
local notation "I" => Grid 4
local notation "e" => torusOperatorMode 1



variable {σ g H M R : ℝ} {X : Bloc}


open Tangent.Even Outer Outer.Start
open Critical.Shape (sample_segment shapeNoise)
local notation "stage" => (F.pinned r₀)

open Shot.Backheat Room

theorem shape_early_cap
    (hj : j ≤ F.grid.k) (z : ℕ → Ω) (v : Input) (l : ℝ) {K : ℝ} (hM : RateProbes (stage) K) :
    ‖h.velocity v z (h.shapeJet φ ψ v l z) j‖ ≤ (1+allGain m K)^j *
      (‖kinetic v.2.1‖ * (stage).reserve + ‖h.shapeJet φ ψ v l z‖) := by
  induction j with
  | zero =>
    rw [pow_zero,one_mul]
    exact le_add_of_nonneg_left (mul_nonneg (norm_nonneg _) (stage).reserve_pos.le)
  | succ j ih =>
    let U := ‖kinetic v.2.1‖ * (stage).reserve + ‖h.shapeJet φ ψ v l z‖
    have hh := allGain_nn m K
    have hu : ‖kinetic v.2.1‖ * (stage).reserve ≤ U := le_add_of_nonneg_right (norm_nonneg _)
    have h₀ : 0 ≤ U := (mul_nonneg (norm_nonneg _) (stage).reserve_pos.le).trans hu
    have hv : ‖kinetic v.2.1‖ * (stage).reserve ≤ (1+allGain m K)^j*U :=
      hu.trans (le_mul_of_one_le_left h₀ (one_le_pow₀ (le_add_of_nonneg_right hh)))
    have hd := ih (Nat.le_of_succ_le hj)
    let D := h.velocity v z (h.shapeJet φ ψ v l z) j
    change ‖D + (stage).update j (h.maskRate j z v D)‖ ≤ _
    refine ((norm_add_le _ _).trans (add_le_add hd (h.kinetic_update hj z hM hv hd))).trans_eq ?_
    unfold U
    ring

local notation "χ₀" => Seed.copy W 0
local notation "ε₀" => h.data.i.ε

private theorem seed_sharp {n : ℕ} (hn : 0 < n) (hg : h.data.g ≤ 1) {T E : ℝ}
    (hφ : Bound ν₀ n (φ.sample χ₀ ε₀) E) (hψ : Bound ν₀ n (ψ.sample χ₀ ε₀) E)
    {v : Input} {l : ℝ} (hv : ‖kinetic v.2.1‖ ≤ T) (hv' : ‖v.2.1.1‖ ≤ T/(stage).startTime) (hn' : ‖v.2.1.2.1‖ ≤ T) (hl : |l| ≤ T) :
    Capped ν₀ n (fun z => ‖kinetic v.2.1‖ * (stage).reserve + ‖h.shapeJet φ ψ v l z‖)
      (T*(stage).reserve + (‖multiplication‖*(T/(stage).startTime*‖(1:Field)‖ + T*(E+(E+E))) +
        T*(‖multiplication‖*E+‖multiplication‖*E))) := by
  have ht := (norm_nonneg _).trans hv
  have hr : ‖r₀.val‖ ≤ 1 := by rw [Real.norm_of_nonneg r₀.property.1]; exact r₀.property.2
  have hN : Capped ν₀ n h.noise (E+(E+E)) := by
    have hu := (hψ.sub hφ hn.ne').scale r₀.val
    refine (hφ.add (hu.mono (mul_le_of_le_one_left (add_nonneg hφ.pos hφ.pos) hr)) hn.ne').capped.major ?_
    filter_upwards [sample_segment φ ψ h.data.i.positive r₀.property (χ₀)] with z hz
    change ‖(segment φ ψ r₀.val r₀.property).sample (χ₀) (ε₀) z‖ ≤ _
    rw [hz]; exact le_rfl
  have hF (χ : UnitTorusMollifier) (hh : Bound ν₀ n (χ.sample χ₀ ε₀) E) :
      Capped ν₀ n (freeNoise χ χ₀ h.data.i w.2.1.2.1) (‖multiplication‖*E) := by
    refine hh.capped.weighted (norm_nonneg multiplication) (.of_forall fun z => ?_)
    have hv : ‖((w.2.1.2.1:ℝ):ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real]
      rw [← (show h.data.g = w.2.1.2.1 from (values h.pos w.2.1 h.inside).2.1)]
      rwa [Real.norm_of_nonneg h.data.g_positive.le]
    exact (norm_smul_le ((w.2.1.2.1:ℝ):ℂ) (multiplication (χ.sample χ₀ ε₀ z))).trans
      ((mul_le_of_le_one_left (norm_nonneg _) hv).trans
        (multiplication.le_opNorm (χ.sample χ₀ ε₀ z)))
  have hs : Capped ν₀ n (fun z => l • shapeSource φ ψ χ₀ h.data.i w.2.1.2.1 z)
      (T*(‖multiplication‖*E + ‖multiplication‖*E)) := by
    refine ((hF ψ hψ).sub (hF φ hφ) hn.ne').weighted ht (.of_forall fun z => ?_)
    exact (norm_smul_le l (shapeSource φ ψ χ₀ h.data.i w.2.1.2.1 z)).trans
      (mul_le_mul_of_nonneg_right ((Real.norm_eq_abs l).le.trans hl) (norm_nonneg _))
  have hc : ‖v.2.1.1 • (1:Field)‖ ≤ T/(stage).startTime*‖(1:Field)‖ :=
    (norm_smul_le v.2.1.1 (1:Field)).trans (mul_le_mul_of_nonneg_right hv' (norm_nonneg _))
  have hd : Capped ν₀ n (fun z => v.2.1.2.1 • h.noise z) (T*(E+(E+E))) := by
    refine hN.weighted ht (.of_forall fun z => ?_)
    exact (norm_smul_le _ _).trans (mul_le_mul_of_nonneg_right
      hn' (norm_nonneg _))
  have he : Capped ν₀ n (fun z => multiplication (v.2.1.1 • (1:Field) - v.2.1.2.1 • h.noise z))
      (‖multiplication‖*(T/(stage).startTime*‖(1:Field)‖ + T*(E+(E+E)))) :=
    ((Bound.constant hc).capped.sub hd hn.ne').weighted (norm_nonneg multiplication)
      (.of_forall fun z => multiplication.le_opNorm _)
  have hu : ‖‖kinetic v.2.1‖ * (stage).reserve‖ ≤ T * (stage).reserve := by
    rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (stage).reserve_pos.le)]
    exact mul_le_mul_of_nonneg_right hv (stage).reserve_pos.le
  exact (Bound.constant hu).capped.add
    ((he.sub hs hn.ne').major (.of_forall fun z => (norm_norm _).le)) hn.ne'



private theorem seed_price {T t r u v : ℝ} (hT : 0 ≤ T) (ht : 0 < t)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hr : 0 ≤ r)
    (ha : 1 ≤ A) (hc : r+u*(v+5) ≤ A) :
    T*(r/t) + (u*(T/t*v + T*(A^4/t+(A^4/t+A^4/t))) +
      T*(u*(A^4/t)+u*(A^4/t))) ≤ A^5*T/t := by
  have he : 1 ≤ A^4 := one_le_pow₀ ha
  have h₁ := le_mul_of_one_le_right (mul_nonneg hT (div_nonneg hr ht.le)) he
  have h₂ := le_mul_of_one_le_right (mul_nonneg (div_nonneg hT ht.le) hv) he
  refine (add_le_add h₁ (add_le_add (mul_le_mul_of_nonneg_left (add_le_add h₂ le_rfl) hu)
    le_rfl)).trans ?_
  refine le_trans (le_of_eq (show _ = (r+u*(v+5))*(A^4*T/t) by ring)) ?_
  exact (mul_le_mul_of_nonneg_right hc (by positivity)).trans_eq (by ring)

open Shot.Backheat Room

def Early (h : (F.pinned r₀).Room w) (p : ℕ) :=
  ∀ {K σ T : ℝ} {X : Bloc} {o l : ℕ}, l ≤ F.grid.k → RateProbes (F.pinned r₀) K →
    shortSize (F.pinned r₀) (forward σ w.2.1.2.1 X) ≤ T →
    (1+allGain m K)^l ≤ A^o →
    Capped ν₀ p (inputJet h σ X l) (A^(o+5)*T/(F.pinned r₀).startTime)

theorem shapeEarlyTangent (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ ψ : UnitTorusMollifier) (m : Method q.setup) (hB : 0 < B) :
    ∀ᶠ A in atTop, ∀ {p : ℕ}, 0 < p → (p:ℝ) ≤ A →
      ∀ {F : ShapeGauges W φ ψ m B A} {r₀ : Shape} {w : Input}
      (h : (F.pinned r₀).Room w), A/2 ≤ -w.1 → h.data.g ≤ 1 → Early h p := by
  let c := q.setup.potential+1+‖multiplication‖*(‖(1:Field)‖+5)
  filter_upwards [Room.sample_variable φ W,Room.sample_variable ψ W,
    eventually_ge_atTop c,eventually_ge_atTop (1/B)] with A ha hu hc hb p hp hp' F r₀ w h hL hg
  let s := F.pinned r₀
  have he : h.data.i.length = -w.1 := record_length h.pos w.2.1
  have hl := hL.trans_eq he.symm
  have hh := he.le.trans h.hi
  have hi : h.data.i.ε = Real.exp (-(-w.1)) := record_scale h.pos w.2.1
  have ht := s.startTime_pos
  have hA := s.pos
  have hx : s.startTime/h.data.i.ε^2 ≤ A := by
    refine le_trans ?_ hb
    rw [hi,Real.exp_neg,inv_pow,div_inv_eq_mul,←Real.exp_nat_mul,le_div_iff₀ hB]
    push_cast
    have hc := mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_left (abs_nonneg (w.2.1.1-1)) :
        B*Real.exp (2*(-w.1)) ≤ _) ht.le
    linarith only [hc,h.clip]
  have hi' := h.data.i.positive


  have ha₁ : 1 ≤ A := by linarith only [s.large]
  have hq : A^2/h.data.i.ε^2 ≤ A^4/s.startTime := by
    rw [le_div_iff₀ ht]
    exact le_trans (b:=A^2*(s.startTime/h.data.i.ε^2)) (le_of_eq (by ring))
      ((mul_le_mul_of_nonneg_left hx (by positivity)).trans
        ((le_of_eq (by ring : A^2*A=A^3)).trans (pow_le_pow_right₀ ha₁ (by decide))))
  intro K σ T X o l hj hpr hd hr
  let v := arcDirectionAt σ w.2.1.2.1 X
  change ‖-X.1‖ + s.startTime*‖v.2.1.1‖ + ‖v.2.1.2.1‖ + ‖kinetic v.2.1‖ ≤ T at hd
  rw [norm_neg,Real.norm_eq_abs] at hd
  have hm := mul_nonneg ht.le (norm_nonneg v.2.1.1)
  have hn := norm_nonneg v.2.1.2.1
  have hk := norm_nonneg (kinetic v.2.1)
  have hf := abs_nonneg X.1
  have hv : ‖kinetic v.2.1‖ ≤ T := by linarith only [hd,hm,hn,hf]
  have ht' := hk.trans hv
  have hseed := seed_sharp h hp hg ((ha hp hp' _ hl hh).mono hq) ((hu hp hp' _ hl hh).mono hq)
    (v:=v) (l:=X.1) hv ((le_div_iff₀ ht).mpr (by linarith only [hd,hn,hk,hf]))
    (by linarith only [hd,hm,hk,hf]) (by linarith only [hd,hm,hk,hn])
  have hs := hseed.mono (seed_price ht' ht (norm_nonneg multiplication) (norm_nonneg (1:Field))
      (add_nonneg q.setup.bound zero_le_one) ha₁ hc)
  refine (hs.weighted (by positivity : 0 ≤ A^o) ?_).mono ?_
  · refine .of_forall fun z => ?_
    exact (shape_early_cap h hj z v X.1 hpr).trans (mul_le_mul hr (le_abs_self _)
      (add_nonneg (mul_nonneg hk s.reserve_pos.le) (norm_nonneg _)) (by positivity))
  rw [pow_add]
  exact le_of_eq (by ring)

end ShapeGauges
end Critical.Shield.Method.Vary
end
