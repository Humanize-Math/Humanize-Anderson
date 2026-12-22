import Critical.TransitLevelLip
import Critical.TransitFreezeSquare
import Critical.MeterLoss

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitLevelDampedInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 680000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
open Trajectory (StripChain Rules)
variable {L M R A c y t : ℝ} {i j : ℕ}
open Trajectory (direction stateBox LocalRay NearLip activeStrip)
open RealAxis (Controlled LawSteps)
local notation "Input" => ℝ × State × State
variable {C α Z : ℝ}


namespace Gauge
variable {w u v : Input} {θ : ℕ → ℝ} {a b : ℕ → Input}
  {s : Gauge W φ m B A}
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))

open Tangent
namespace Shot
variable {X V : ℝ} (p : s.Shot (-Critical.Budget.a*Z))

private theorem sq_damped_average {Y : Type} [MeasurableSpace Y] {μ : Measure Y}
    [IsProbabilityMeasure μ] {F G : Y → ℝ} (hf : Integrable F μ) (hg : Integrable G μ)
    (hi : Integrable (fun y => (F y-G y)^2) μ) :
    ((∫ y, F y ∂μ) - ∫ y, G y ∂μ)^2 ≤ ∫ y, (F y-G y)^2 ∂μ := by
  let c := ∫ y, F y - G y ∂μ
  have hh : ∀ y, 2*c*(F y-G y) - c^2 ≤ (F y-G y)^2 := fun y => by
    nlinarith only [sq_nonneg (F y-G y-c)]
  have he := integral_mono (((hf.sub hg).const_mul (2*c)).sub (integrable_const (c^2))) hi hh
  have hfg : Integrable (fun y => F y - G y) μ := hf.sub hg
  simp only [Pi.sub_apply] at he
  rw [integral_sub (hfg.const_mul (2*c)) (integrable_const (c^2)),
    integral_const_mul,integral_const,Measure.real,measure_univ,ENNReal.toReal_one,one_smul] at he
  rw [← integral_sub hf hg]
  exact le_trans (show c^2 ≤ 2*c*c-c^2 by linarith) he


include p in
theorem damped_change (h : s.Large X Z) {f : Fourier → ℝ} (hf : Controlled Z f)
    (hu : s.Room u) (hv : s.Room v) (he : u.1 = v.1) :
    dist (s.still Z f u) (s.still Z f v) ≤ X^23*Real.exp (historyExponent m*A)*dist u v := by
  obtain ⟨R,hr,hr',hh⟩ := scale_window hu
  have heq : hu.indexScale = hv.indexScale := by
    apply Subtype.ext
    change hu.data.i.ε = hv.data.i.ε
    rw [Room.data,Room.data,record_scale,record_scale,he]
  have hu' := hh.self_of_nhds hu
  have hv' := hu'
  rw [heq] at hv'
  obtain ⟨hi,hb⟩ := still_square h p hu hv hf hr hr' hu' hv'
  have ha := sq_damped_average (p.integrable_still _ hf u) (p.integrable_still _ hf v) hi
  rw [p.average_still hf hu,p.average_still hf hv,Real.dist_eq]
  have hL : 0 < X := h.account.pos
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs]
  exact (ha.trans hb).trans_eq (by ring)
end Shot

open Trajectory.Body.Link
variable {D₀ T : ℝ} {a₁ u₁ : ℝ} {g : Gauge W φ m.half B (scale (j+1))}
  {w₁ y₁ : Record.Box} {c₁ : ℝ → ℝ}

def levelStill (g : Gauge W φ m.half B (scale (j+1))) (w y : Record.Box)
    (c : ℝ → ℝ) (f : Fourier → ℝ) (t : ℝ) :=
  g.still (scale (j+1)) f (-(scale (j+1)),curve (j+1) w y (t,c t),0)

theorem LevelPath.still_lip (h : g.LevelPath J R T w₁ y₁ a₁ u₁ c₁)
    (e : Ends (β/2) D₀ (j+1) w₁ y₁) (d : Window D₀ T (scale (j+1)))
    (hs : 1/Real.sqrt (scale (j+1)) ≤ (β/2)/1024)
    {X : ℝ} (hl : g.Large X (scale (j+1)))
    {f : Fourier → ℝ} (hf : Controlled (scale (j+1)) f) :
    ∃ C : ℝ≥0, LipschitzOnWith C (g.levelStill w₁ y₁ c₁ f) (Icc 0 1) := by
  obtain ⟨hj,hy⟩ := g.test_index hl.charges
  let p : g.Shot (-Critical.Budget.a*scale (j+1)) := ⟨hj,hy⟩
  obtain ⟨C,hC⟩ := h.input_lip e d
  have hr (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :=
    g.room_end (h.safe t ht).toInside ((h.safe t ht).small.trans hs)
  let L := X^23*Real.exp (historyExponent m.half*scale (j+1))
  have hL : 0 ≤ L := by have := hl.account.pos; unfold L; positivity
  refine ⟨⟨L*C,mul_nonneg hL C.coe_nonneg⟩,LipschitzOnWith.of_dist_le_mul ?_⟩
  intro t ht u hu
  have hv := (p.damped_change hl hf (hr t ht) (hr u hu) rfl).trans
    (mul_le_mul_of_nonneg_left (hC.dist_le_mul _ ht _ hu) hL)
  rw [← mul_assoc L (C:ℝ) (dist t u)] at hv
  exact hv

end Gauge
end Critical.Shield.Method.Vary
