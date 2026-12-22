import Critical.TangentDuoField

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance restartMacroRingFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 120000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}
open Tangent
namespace Gauge
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)

open VaryMatrix
open scoped ContinuousMap


open Tangent.Cylindrical


open Channel
open Tangent.Cylindrical.Local
open Tangent.Cylindrical.Local.Lattice
open scoped ScoreNoise
open Tangent.Radii
open Lifts (MatrixData)

variable {θ C : ℝ}



variable {h : s.Room w} {D₀ : ℝ}


namespace Room
open RealAxis.HeatSymbol Outer Outer.Residual
open Alarm.OffBall.Collar Alarm.OffBall Alarm.OffBall.Source
open Shot Board
variable {γ : ℝ} {hj : j ≤ s.grid.k} {hy : y ∈ s.grid.arc j}

theorem Focused.terminal_scale {D : ℝ} (p : h.Focused hj hy γ D) (hD : 1 ≤ D) (hd : D ≤ A) (hi : j < s.grid.k)
    (hy' : y ≤ -β*A) (hr : Board.ReadySwitch s)
    (hβ : 1/β ≤ Real.exp A) (hs : 4608*(A^2*Real.exp (-β*A)) ≤ 1)
    (he : leak A (γ*D) ≤ 1) (hg : Rings.ringGain ≤ Real.exp A) :
    h.RingScale hj hy (γ*D) D := by
  let a := h.contact hj hy
  let L := Real.exp A
  have ha := hr.1
  have h₁ : 1 ≤ A := by linarith only [ha]
  have hp := Real.one_le_exp_iff.mpr s.pos.le
  have hb := hr.2.2 h hj hy
  have ht : a.S⁻¹ ≤ L^6 := by
    change (time (-y))⁻¹ ≤ _
    rw [time,neg_neg]
    exact hb.start
  have hu : Real.sqrt (s.grid.t (j+1)) ≤ 2*Real.exp y := by
    have hh := (s.grid.onArc hj hy).before
    change s.grid.t j ≤ time (-y) at hh
    rw [time,neg_neg] at hh
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, (s.grid.step j hi).2.trans ?_⟩
    rw [mul_pow]
    exact mul_le_mul (by linarith only [q.setup.step,q.setup.small]) hh
      (s.grid.pos _).le (by norm_num)
  have he' : Real.exp y ≤ D*A*Real.exp y :=
    le_mul_of_one_le_left (Real.exp_pos _).le (one_le_mul_of_one_le_of_one_le hD h₁)
  have hm : D*A*Real.exp y ≤ A^2*Real.exp (-β*A) :=
    mul_le_mul ((mul_le_mul_of_nonneg_right hd s.pos.le).trans_eq (sq A).symm)
      (Real.exp_le_exp.mpr hy') (Real.exp_pos _).le (sq_nonneg _)
  have hl : L^13 ≤ L^39 := pow_le_pow_right₀ hp (by decide)
  refine ⟨(Real.exp_pos _).trans_le he',hu.trans (mul_le_mul_of_nonneg_left he' (by norm_num)),
    by linarith only [hm,hs],one_le_pow₀ hp,
    by unfold leak; positivity,he,?_,hg.trans (le_self_pow₀ hp (by decide)),
    fun z => (hb.bare z).trans (pow_le_pow_right₀ hp (by decide)),?_,
    ht.trans (pow_le_pow_right₀ hp (by decide)),?_⟩
  · exact (inv_anti₀ (by positivity) (pow_le_pow_left₀ (Real.exp_pos _).le he' 2)).trans
      (hb.start.trans (pow_le_pow_right₀ hp (by decide)))
  · intro z
    exact (a.solve z).choose_spec.2.trans ((div_le_div_of_nonneg_right
      (h.observation_time hj hy) q.beta.le).trans (hβ.trans (le_self_pow₀ hp (by decide))))
  · intro z x
    have h₃ : ‖a.G z (markedSource a x)‖ ≤ L^13 :=
      (p.bounded z x).trans (pow_le_pow_right₀ hp (by decide))
    refine ⟨(p.size x).trans hl,h₃.trans hl,?_,?_⟩
    · have hp' : 12 ≤ L^13 :=
        (show 12 ≤ L by linarith only [hb.large]).trans (le_self_pow₀ hp (by decide))
      simpa only [← pow_mul] using slot_graph a hp'
        ((hb.bare z).trans (pow_le_pow_right₀ hp (by decide)))
        (ht.trans (pow_le_pow_right₀ hp (by decide))) (p.size x) h₃
    · exact p.tail z x


/-- The uniform cut is made at a fixed multiple of A times the physical radius.
This remains valid up to the last face of the shorter grid. -/
theorem terminal_rings [Nonempty Ω]
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ) :
    ∀ᶠ A in atTop, focusRatio m ≤ A ∧
      ∀ {s : Gauge W φ m B A} {w : Input} (h : s.Room w) {i : ℕ} (hi : i < s.grid.k)
        {t : ℝ} (ht : t ∈ s.grid.arc i), t ≤ -β*A →
        h.RingScale hi.le ht ((open_focused q).choose * focusRatio m) (focusRatio m) := by
  let L := focusRatio m
  have hx := (open_focused q).choose_spec.2
  obtain ⟨hpos,_,hc'⟩ := focusRatio_ge m
  have he : 7 ≤ (open_focused q).choose*L := by
    unfold L
    linarith only [hc',historyExponent_nonneg m]
  have hz := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (↑(2:ℕ):ℝ)
    β q.beta).const_mul 4608
  rw [mul_zero] at hz
  filter_upwards [hx,switch_ready W φ m B,
    Real.tendsto_exp_atTop.eventually (eventually_ge_atTop (1/β)),
    ring_threshold he,eventually_ge_atTop L,
    hz.eventually (ge_mem_nhds zero_lt_one),
    eventually_ge_atTop (2*Real.pi/β)]
    with A hopen hready hβ hb hL hshort hπ
  refine ⟨hL,?_⟩
  intro s w h i hi t ht ht'
  have hs : 4608*(A^2*Real.exp (-β*A)) ≤ 1 := by
    rw [← Real.rpow_natCast];exact hshort
  refine Focused.terminal_scale (h:=h) (hopen h hi.le ht (hready s) ?_ hpos)
    hpos hL hi ht' (hready s) hβ hs hb.2.2.2 hb.2.1
  refine ⟨Real.exp_le_one_iff.mpr (ht'.trans (by nlinarith only [mul_pos q.beta s.pos])),?_⟩
  rw [← le_div_iff₀ (Real.exp_pos t),one_div,←Real.exp_neg]
  linarith only [Real.add_one_le_exp (-t),ht',(div_le_iff₀ q.beta).mp hπ]

end Room
end Gauge
end Critical.Shield.Method.Vary
