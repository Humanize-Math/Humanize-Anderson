import PaperAlignment.ShapeSolveRecords
import Critical.AnnulusEvenMany

/-! A coarse history bound for the discarded events. Both original mollifiers enter explicitly. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body TwoLoop.Return.FinitePart
open scoped FixedMass NNReal InnerProductSpace
local instance solveFeeOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 725000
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


open Tangent.Even
open scoped ENNReal

def feeCap (v : Input) (l : ℝ) :=
  ‖v.2.1.2.2‖ * (F.pinned r₀).reserve +
  (B/h.data.i.ε^2/(Real.pi/Real.sqrt (A+2))*|v.2.1.2.1| +
    h.data.g*(|l| * (Real.exp (6*A)+Real.exp (6*A))) + |v.2.1.1|)

theorem shape_input_fee {n : ℕ} (hn : 0 < n)
    (hφ : Bound ν₀ n (φ.sample (Seed.copy W 0) h.data.i.ε) (Real.exp (6*A)))
    (hψ : Bound ν₀ n (ψ.sample (Seed.copy W 0) h.data.i.ε) (Real.exp (6*A)))
    (v : Input) (l : ℝ) :
    Bound ν₀ n (inputFee h v l) (feeCap h v l) := by
  have hc (c : ℝ) (hc : 0 ≤ c) : Bound ν₀ n (fun _ => c) c := by
    refine ⟨hc,aestronglyMeasurable_const,?_⟩
    have hu : ∀ᵐ _ ∂ν₀, ‖c‖ ≤ c := .of_forall fun _ => (Real.norm_of_nonneg hc).le
    simpa only [measure_univ,ENNReal.one_rpow,one_mul,mul_one] using
      (eLpNorm_le_of_ae_bound (p:=(n:ℝ≥0∞)) (f:=fun _ => c) hu)
  have he := (((hψ.sub hφ hn.ne').norm.scale |l|).scale h.data.g)
  rw [Real.norm_of_nonneg h.data.g_positive.le,Real.norm_of_nonneg (abs_nonneg _)] at he
  have hb := ((F.pinned r₀).start 0).hb
  have hk := Shot.reserve_nn (F.pinned r₀)
  exact (hc _ (mul_nonneg (norm_nonneg v.2.1.2.2) hk)).add
    (((hc (B/h.data.i.ε^2/(Real.pi/Real.sqrt (A+2))*|v.2.1.2.1|) (by positivity)).add he
      hn.ne').add (hc _ (abs_nonneg v.2.1.1)) hn.ne') hn.ne'

include hw in
theorem shape_velocity_cap (v : Input) (l : ℝ) (hv : v.1 = 0)
    (hj : j ≤ F.grid.k) :
    ∀ᵐ z ∂(ν₀).restrict (h.safe j),
      ‖h.velocity v z (h.shapeJet φ ψ v l z) j‖ ≤
        (1+amplification m)^j * inputFee h v l z := by
  obtain ⟨t,r,ht,ht',hr,ha⟩ := angular_ray hw v l
  let a := fun k => w + t k • v
  have hc : Chord t (fun k => (r k).val) (fun _ => r₀.val) r₀.val l := by
    rw [show (fun k => (r k).val) = (fun k => r₀.val + t k • l) from funext hr]
    exact Chord.directional _ (.of_forall ht) ht' tendsto_const_nhds
  have hb : Chord t a (fun _ => w) w v :=
    Chord.directional _ (.of_forall ht) ht' tendsto_const_nhds
  have he (k) : (a k).1 = w.1 := by simp [a,hv]
  let d := fun k z => (t k)⁻¹ • ((F.pinned (r k)).potentialAt j (a k) z -
    (F.pinned r₀).potentialAt j w z)
  have hy : ∀ᵐ z ∂(ν₀).restrict (h.safe j), Tendsto (fun k => d k z) atTop
      (𝓝 (h.velocity v z (h.shapeJet φ ψ v l z) j)) := by
    filter_upwards [ae_restrict_of_ae (shape_velocity (rᵦ := fun _ => r₀)
      h ha (fun _ => h) he (fun _ => rfl) hc hb hj),ae_restrict_mem (h.safe_meas hj)] with z hz hs
    exact (hz hs).vel
  have hd (k) : ∀ᵐ z ∂(ν₀).restrict (h.safe j),
      ‖d k z‖ ≤ (1+amplification m)^j * inputFee h v l z :=
    ae_restrict_of_ae (history_change h (ha k) hv (hr k) (ht k) hj)
  filter_upwards [hy,ae_all_iff.mpr hd] with z hz hh
  exact le_of_tendsto hz.norm (.of_forall hh)

include hw in
theorem shape_velocity_fee {n : ℕ} (hn : 0 < n) (hj : j ≤ F.grid.k)
    (hφ : Bound ν₀ n (φ.sample (Seed.copy W 0) h.data.i.ε) (Real.exp (6*A)))
    (hψ : Bound ν₀ n (ψ.sample (Seed.copy W 0) h.data.i.ε) (Real.exp (6*A)))
    (v : Input) (l : ℝ) (hv : v.1 = 0) :
    Bound ν₀ n ((h.safe j).indicator (fun z => h.velocity v z (h.shapeJet φ ψ v l z) j))
      (Real.exp (historyExponent m*A)*feeCap h v l) := by
  have ha := amplification_nonneg m
  have hf := (shape_input_fee h hn hφ hψ v l).mono_measure (Measure.restrict_le_self (s:=h.safe j))
  have hg : 0 ≤ (1+amplification m)^j := by positivity
  have he : 1+amplification m ≤ Real.exp (amplification m) := by
    rw [add_comm]; exact Real.add_one_le_exp _
  have hx : (1+amplification m)^j ≤ Real.exp (historyExponent m*A) := by
    refine (pow_le_pow_left₀ (by positivity) he _).trans ?_
    rw [← Real.exp_nat_mul,Real.exp_le_exp,historyExponent,mul_assoc,mul_comm (j:ℝ)]
    exact mul_le_mul_of_nonneg_left ((Nat.cast_le.mpr hj).trans F.grid.count) ha
  have h₀ := (finite_velocity h hw v l hv hj hn.ne').1
  refine ((hf.weighted hg h₀ ?_).indicator (h.safe_meas hj)).mono
    (mul_le_mul_of_nonneg_right hx hf.pos)
  filter_upwards [shape_velocity_cap h hw v l hv hj] with z hz
  rw [Real.norm_of_nonneg (inputFee_nonneg h v l z)]
  exact hz

end ShapeGauges
end Critical.Shield.Method.Vary
