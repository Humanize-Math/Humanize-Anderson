import PaperAlignment.ShapeSolveFar
import Critical.AnnulusFrozenInflation
import Critical.AnnulusEvenMany

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body TwoLoop.Return.FinitePart
open scoped FixedMass NNReal InnerProductSpace
local instance shapeMovedHighOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 970000
set_option synthInstance.maxHeartbeats 90000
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

private theorem full_velocity_cap
    (hj : j ≤ F.grid.k) (z : ℕ → Ω) (v : Input) (l : ℝ) (hM : 103 < m.H) :
    ‖h.velocity v z (h.shapeJet φ ψ v l z) j‖ ≤ (1+amplification m)^j *
      (‖v‖ * (stage).reserve + ‖h.shapeJet φ ψ v l z‖) := by
  induction j with
  | zero =>
    rw [pow_zero,one_mul]
    exact le_add_of_nonneg_left (mul_nonneg (norm_nonneg _) (stage).reserve_pos.le)
  | succ j ih =>
    let U := ‖v‖ * (stage).reserve + ‖h.shapeJet φ ψ v l z‖
    have hh := amplification_nonneg m
    have hu : ‖v‖ * (stage).reserve ≤ U := le_add_of_nonneg_right (norm_nonneg _)
    have h₀ : 0 ≤ U := (mul_nonneg (norm_nonneg _) (stage).reserve_pos.le).trans hu
    have hv : ‖v‖ * (stage).reserve ≤ (1+amplification m)^j*U :=
      hu.trans (le_mul_of_one_le_left h₀ (one_le_pow₀ (le_add_of_nonneg_right hh)))
    have hd := ih (Nat.le_of_succ_le hj)
    let D := h.velocity v z (h.shapeJet φ ψ v l z) j
    change ‖D + (stage).update j (h.maskRate j z v D)‖ ≤ _
    refine ((norm_add_le _ _).trans (add_le_add hd (h.capped_update hM hj z hv hd))).trans_eq ?_
    unfold U
    ring

local notation "χ₀" => Seed.copy W 0
local notation "ε₀" => h.data.i.ε

private theorem seed_full {n : ℕ} (hn : 0 < n) (hg : h.data.g ≤ 1) {T E : ℝ}
    (hφ : Bound ν₀ n (φ.sample χ₀ ε₀) E) (hψ : Bound ν₀ n (ψ.sample χ₀ ε₀) E)
    {v : Input} {l : ℝ} (hv : ‖v‖ ≤ T) (hl : |l| ≤ T) :
    Capped ν₀ n (fun z => ‖v‖ * (stage).reserve + ‖h.shapeJet φ ψ v l z‖)
      (T*(stage).reserve + (‖multiplication‖*(T*‖(1:Field)‖ + T*(E+(E+E))) +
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
  have hb : ‖v.2.1‖ ≤ T := (norm_fst_le v.2).trans ((norm_snd_le v).trans hv)
  have hc : ‖v.2.1.1 • (1:Field)‖ ≤ T*‖(1:Field)‖ :=
    (norm_smul_le v.2.1.1 (1:Field)).trans (mul_le_mul_of_nonneg_right ((norm_fst_le v.2.1).trans hb) (norm_nonneg _))
  have hd : Capped ν₀ n (fun z => v.2.1.2.1 • h.noise z) (T*(E+(E+E))) := by
    refine hN.weighted ht (.of_forall fun z => ?_)
    exact (norm_smul_le _ _).trans (mul_le_mul_of_nonneg_right
      ((norm_fst_le v.2.1.2).trans ((norm_snd_le v.2.1).trans hb)) (norm_nonneg _))
  have he : Capped ν₀ n (fun z => multiplication (v.2.1.1 • (1:Field) - v.2.1.2.1 • h.noise z))
      (‖multiplication‖*(T*‖(1:Field)‖ + T*(E+(E+E)))) :=
    ((Bound.constant hc).capped.sub hd hn.ne').weighted (norm_nonneg multiplication)
      (.of_forall fun z => multiplication.le_opNorm _)
  have hu : ‖‖v‖ * (stage).reserve‖ ≤ T * (stage).reserve := by
    rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (stage).reserve_pos.le)]
    exact mul_le_mul_of_nonneg_right hv (stage).reserve_pos.le
  exact (Bound.constant hu).capped.add
    ((he.sub hs hn.ne').major (.of_forall fun z => (norm_norm _).le)) hn.ne'


private theorem seed_full_price {c r z T : ℝ} (hc : 0 ≤ c) (hr : 0 ≤ r) (ht : 0 ≤ T)
    (ha : 0 ≤ A) (hz : z ≤ Real.exp (8*A)) (hk : 1+c*(r+5) ≤ Real.exp (6*A)) :
    T*z + (c*(T*r + T*(Real.exp (6*A)+(Real.exp (6*A)+Real.exp (6*A)))) +
      T*(c*Real.exp (6*A)+c*Real.exp (6*A))) ≤ Real.exp (14*A)*T := by
  let Z := Real.exp (8*A)
  have he : Real.exp (6*A) ≤ Z := Real.exp_le_exp.mpr (by linarith only [ha])
  have he' : 1 ≤ Z := Real.one_le_exp_iff.mpr (by positivity)
  have hu : T*r ≤ T*r*Z := le_mul_of_one_le_right (by positivity) he'
  have hf := mul_le_mul_of_nonneg_left he hc
  refine (add_le_add (mul_le_mul_of_nonneg_left hz ht) (add_le_add
    (mul_le_mul_of_nonneg_left (add_le_add hu
      (mul_le_mul_of_nonneg_left (add_le_add he (add_le_add he he)) ht)) hc)
    (mul_le_mul_of_nonneg_left (add_le_add hf hf) ht))).trans ?_
  refine le_trans (le_of_eq (show _ = (1+c*(r+5))*Z*T by unfold Z; ring)) ?_
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hk
    (Real.exp_pos _).le) ht).trans_eq ?_
  rw [← Real.exp_add]
  ring_nf

theorem shape_jet_full {n : ℕ} (hn : 0 < n)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ ψ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ) (hM : 103 < m.H) :
    ∀ᶠ A in atTop, ∀ {F : ShapeGauges W φ ψ m B A} {r₀ : Shape} {w : Input}
      (h : (F.pinned r₀).Room w), A/2 ≤ -w.1 → h.data.g ≤ 1 → ∀ {l}, l ≤ F.grid.k →
      ∀ {σ X H}, ‖forward σ w.2.1.2.1 X‖ ≤ Real.exp (13*A)*H →
        Capped ν₀ n (inputJet h σ X l) (Real.exp ((historyExponent m+27)*A)*H) := by
  let c := 1 + ‖multiplication‖*(‖(1:Field)‖+5)
  filter_upwards [Room.sample_high hn φ W,Room.sample_high hn ψ W,
    shape_account W φ ψ m B,eventually_ge_atTop c] with A ha hb hc hu F r₀ w h hL hg l hl σ X H hv
  let T := Real.exp (13*A)*H
  let v := arcDirectionAt σ w.2.1.2.1 X
  have ht : 0 ≤ T := (norm_nonneg _).trans hv
  have h₁ : ‖v‖ ≤ T := by
    have hh : ‖v.2.1‖ ≤ T := (norm_fst_le (forward σ w.2.1.2.1 X).2).trans
      ((norm_snd_le (forward σ w.2.1.2.1 X)).trans hv)
    rw [Prod.norm_def,Prod.norm_def v.2]
    exact max_le ((show ‖(0:ℝ)‖ = 0 from norm_zero).le.trans ht) (max_le hh ((show ‖(0:State)‖ = 0 from norm_zero).le.trans ht))
  have h₂ : |X.1| ≤ T := by
    have hh : ‖-X.1‖ ≤ T := (norm_fst_le (forward σ w.2.1.2.1 X)).trans hv
    rwa [norm_neg,Real.norm_eq_abs] at hh
  have he : h.data.i.length = -w.1 := record_length h.pos w.2.1
  have hl' := hL.trans_eq he.symm
  have hh := he.le.trans h.hi
  have hseed := seed_full h hn hg (ha _ hl' hh) (hb _ hl' hh) h₁ h₂
  have hs : (F.pinned r₀).reserve ≤ Real.exp (8*A) := by
    refine (hc r₀ (F.pinned r₀)).reserve.trans_eq ?_
    rw [←Real.exp_nat_mul]
    push_cast
    ring_nf
  have hA := (F.pinned r₀).pos
  have hK : 1+‖multiplication‖*(‖(1:Field)‖+5) ≤ Real.exp (6*A) :=
    hu.trans (by linarith only [hA,Real.add_one_le_exp (6*A)])
  have hz := hseed.mono (seed_full_price (norm_nonneg multiplication) (norm_nonneg (1:Field)) ht hA.le hs hK)
  have hAmp := amplification_nonneg m
  have hx : (1+amplification m)^l ≤ Real.exp (historyExponent m*A) := by
    refine (pow_le_pow_left₀ (by positivity)
      ((add_comm _ _).le.trans (Real.add_one_le_exp _)) l).trans ?_
    rw [← Real.exp_nat_mul,Real.exp_le_exp,historyExponent,mul_assoc,mul_comm (l:ℝ)]
    exact mul_le_mul_of_nonneg_left ((Nat.cast_le.mpr hl).trans F.grid.count) hAmp
  refine (hz.weighted (by positivity : 0 ≤ (1+amplification m)^l) ?_).mono ?_
  · refine .of_forall fun z => ?_
    rw [Real.norm_of_nonneg (add_nonneg
      (mul_nonneg (norm_nonneg _) (F.pinned r₀).reserve_pos.le) (norm_nonneg _))]
    exact full_velocity_cap h hl z v X.1 hM
  refine (mul_le_mul_of_nonneg_right hx hz.pos).trans_eq ?_
  unfold T
  rw [←mul_assoc, ←mul_assoc, ←Real.exp_add, ←Real.exp_add]
  ring_nf

end ShapeGauges
end Critical.Shield.Method.Vary
end