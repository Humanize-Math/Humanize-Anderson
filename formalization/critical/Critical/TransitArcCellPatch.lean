import Critical.TransitArcCellRate
import Critical.TransitArcCellSlopes

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance firstCellPatchInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 670000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body

open MeanPath
namespace Gauge
variable (s : Gauge W φ m B N) {M : ℝ} {x : State} {j : ℕ} {u : ℝ}


open Trajectory.Body.Link LinearFlow LinearFlow.GridLine Secant Coordinates
variable {A R l r κ C T D₀ δ θ ξ M₀ : ℝ} {p z p' z' : Record.Box}
  {v : Gauge W φ m B (scale j)} {v' : Gauge W φ m.half B (scale (j+1))}
  {c : ℝ → ℝ} {k i : ℕ}

variable {b : ℝ → State} {a L : Coordinates.Kinetic} {Hs σ : ℝ}
  {pulse₀ : (ℕ → Ω) → UnitTorusOperator}

local notation "law₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "η₀" => constantMode (Seed.copy W 0)

variable {y : ℝ}
local notation "τ" => RealAxis.HeatSymbol.time

open Critical.Trajectory.FirstContact.Outer.Residual
local notation "Op" => UnitTorusOperator

local notation "H₀" => UnitTorusL2
local notation "P₀" => Seed.product P
variable {D' ε H E : ℝ} {n : ℕ}


variable {f g : H₀} {x' : State} {d : ℝ} {a₁ a₂ : UnitTorus}


def FirstPatch (P : ProbabilityMeasure Ω) (T : Ω → Op) (M E D κ : ℝ) : Prop :=
  ∃ T₀ : Ω → Tape 0, 0 ≤ E ∧ SeparateTape P T₀ (D*Real.exp (-M)) ∧
    Critical.Trajectory.FirstContact.Outer.Residual.Local P T₀ (localEntry T)
      (Real.exp (-M)) E D κ

theorem FirstPatch.localize {T : Ω → Op} (hp : FirstPatch P T M E D' κ)
    (hm : 0 < M) (hc : ∀ {f g : H₀}, ‖f‖ ≤ 16*(Real.exp (-M))^2 →
      ‖g‖ ≤ 16*(Real.exp (-M))^2 →
      RMS P (localEntry T f g) ((Real.exp (-M))^2*(C/N))) :
    FirstLocal P T C D' κ E N 0 := by
  obtain ⟨T₀,he,h₁,h₂⟩ := hp
  exact ⟨_,_,_,T₀,Real.exp_pos _,Real.exp_le_one_iff.mpr (neg_nonpos.mpr hm.le),
    he,by rw [pow_zero,mul_one],h₁,h₂,fun {_ _ _ _} hf hg => hc hf.size hg.size⟩

theorem first_patch_moments (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (hB : 0 < B)
    (hd : 0 < D') (hk : 0 < κ) (hj : 800 < J) (E : ℝ) :
    ∀ᶠ N in atTop, ∀ {M : ℝ} {g : Gauge W φ m B M}
      {a L : Coordinates.Kinetic} {b : ℝ → State} {σ r l T : ℝ} {Q : (ℕ → Ω) → Op},
      N ≤ M → M ≤ 2*N → T ≤ J → 0 < σ → ‖a‖ ≤ β/1024 → ‖L‖ ≤ 1 →
      g.Line b r l → r ∈ Ioo (0:ℝ) 1 →
      (∀ t ∈ Icc (0:ℝ) 1, (b t).1 ∈ Ioo (low M T) (high M T) ∧ ‖kinetic (b t)‖ ≤ β/1024) →
      HasDerivAt (fun u => kinetic (b u)) (σ • L) r →
      |σ⁻¹*l| ≤ 800/Real.sqrt N → MassMotion M N J σ b r →
      (∀ᵐ z ∂law₀, HasDerivAt (fun u => Meter.reaction (g.gridPhase 0 (b u))
        (g.grid.t 0) a z) (Q z) r) →
      FirstPatch P₀ (g.firstOp a (b r)) M E D' κ →
      (∀ᶠ u in 𝓝[≠] r, FirstPatch P₀ (g.firstSecant a L b σ r u) M E D' κ) →
      firstSpread law₀ (g.firstSquare a (b r)) (N^(1/100:ℝ)) N ∧
      firstSpread law₀ (g.firstMark a L b σ r) (N^(1/100:ℝ)) N := by
  have hJ : 0 ≤ J := by linarith only [hj]
  have hi : Tendsto (fun u : ℝ => Real.exp (-u)*(2*(φ.radius+3))) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.mul_const (2*(φ.radius+3)))
  obtain ⟨m₀,hm₀⟩ := eventually_atTop.mp (hi.eventually (gt_mem_nhds zero_lt_one))
  filter_upwards [first_local_moments W φ m B hd hk (firstRate_large q φ hB.le hJ) E 0,
    eventually_ge_atTop (1:ℝ),eventually_ge_atTop m₀] with
    N h hn hm M g a L b σ r l T Q hl hu hT hσ ha hL hf hr hc hD hs hv hz ht hq
  have hp := zero_lt_one.trans_le hn
  have hi' := hm₀ M (hm.trans hl)
  have he : ∀ᶠ u in 𝓝 r, u ∈ Icc (0:ℝ) 1 := Icc_mem_nhds hr.1 hr.2
  have hcell (u) (hu' : u ∈ Icc (0:ℝ) 1) :=
    first_cell hn hl hu (hf.domain u hu') (hc u hu').1 hT hj.le
  have hr' := Ioo_subset_Icc_self hr
  have h₀ := (hc r hr').2
  refine h (Hs:=g.grid.t 0/(β/2)) hf hr ?_ hz (ht.localize g.pos
    ((hcell r hr').rms g hp hi' hJ h₀ ha)) ?_
  · filter_upwards [he] with u hu'
    have h₁ := hf.domain u hu'
    have h₂ := (hc u hu').2
    exact ⟨(g.room_end h₁ h₂).physical_frame 0,(g.gap_gridPhase (Nat.zero_le _) h₁ h₂ ha).origin⟩
  filter_upwards [hq,hf.cell_step hp hj hs hv,first_kinetic_step hσ hD hL,
    he.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with u hh hstep hG hu' he'
  have hu₀ : u ≠ r := he'
  exact hh.localize g.pos (hstep.rms g hn hu hi' hJ
    (mul_ne_zero (inv_ne_zero hσ.ne') (inv_ne_zero (sub_ne_zero.mpr hu₀)))
    (hcell u hu') (hcell r hr') (hc u hu').2 h₀ ha hL hG)

end Gauge
end Critical.Shield.Method.Vary
