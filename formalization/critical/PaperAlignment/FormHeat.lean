import PaperAlignment.FormBill
import PaperAlignment.PrefixWindows

/-! From the continuous two-end Gaussian window to every fixed
geometric threshold of the selection experiment. -/
noncomputable section
namespace Critical.Shield.Alarm.Selection
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Method Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 3500

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J L T : ℝ} {q : Plan β} {m : Method q.setup}
  {rates : Contact.Rates} {e : TailRange} {a : Course (Space Ω) m}
  {k j : ℕ}
open OffBall.Source Method.Vary Mass.Force Scan Contact.HeatBudget Rows
variable {σ : ℝ} {scope : Course (Space Ω) m → Prop}
  {v : ℕ → Visit (supply P) scope}

theorem threshold_upper (ha : AdmissibleRecord W φ q m L B J a) (hn : 1 ≤ a.i.length) :
    paperThreshold a.i ≤ roughThreshold (2*Real.pi) a.i.length 4 := by
  let i := a.i
  have hp := i.length_pos
  have h₀ : 1 ≤ (⌊i.length⌋₊:ℝ) := by
    exact_mod_cast (show 1 ≤ ⌊i.length⌋₊ from Nat.floor_pos.mpr hn)
  have he := Real.log_le_log (zero_lt_one.trans_le h₀) (Nat.floor_le hp.le)
  change i.strength/Real.sqrt i.length*(1+Real.log (⌊i.length⌋₊:ℝ))^4 ≤
    2*Real.pi*i.length^(-1/2:ℝ)*(1+Real.log i.length)^4
  rw [show -(1:ℝ)/2 = -(1/2) by ring,Real.rpow_neg hp.le,
    ← Real.sqrt_eq_rpow,← div_eq_mul_inv]
  exact mul_le_mul (div_le_div_of_nonneg_right ha.strength (Real.sqrt_nonneg _))
    (pow_le_pow_left₀ (add_nonneg zero_le_one (Real.log_nonneg h₀))
      (add_le_add le_rfl he) _) (by positivity) (by positivity)

def RowControl (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (L B J : ℝ)
    (rates : Contact.Rates) (hσ : 0 < σ) :=
  ∃ c : ℝ, 0 < c ∧ ∀ {s : Course (Space Ω) m → Prop}
    (v : ℕ → Visit (supply P) s), Tendsto (length v) atTop atTop →
    (∀ n, ObservedRecord W φ q m L B J rates (v n).p (v n).j) → Prices v hσ c

theorem row_control (hσ : 0 < σ) (hu' : σ ≤ 1/16)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (L B J : ℝ) (d : Family m) :
    ∃ f : ℝ, 0 < f ∧ ∀ {rates : Contact.Rates} {e : TailRange},
      PeelControl W φ q m L B J rates e → e.f = f → e.z ≤ 1 →
      RowControl W φ m L B J rates hσ := by
  obtain ⟨f,hf,hw⟩ := thermal_window hσ hu' le_rfl W φ m L B J d.profiles d.moving
  refine ⟨f,hf,?_⟩
  intro rates e he hef hez
  obtain ⟨c,hc,hh⟩ := hw he hef hez
  refine ⟨c,hc,?_⟩
  intro s v hl ha k
  filter_upwards [hl.eventually hh,hl.eventually_ge_atTop (1:ℝ),
    hl.eventually ((tendsto_roughThreshold_atTop_zero (2*Real.pi) 4).eventually
      (ge_mem_nhds (level_pos k)))] with n hn hn' hk d o
  let b := v n
  let j := b.j-d
  have hj : j ≤ b.j := Nat.sub_le _ _
  have hx : Scan.top b d ∈ b.p.r.arc j := by
    have hh := b.p.r.arc_right j
    rw [Mesh.logPoint,min_eq_left (show j+1 ≤ b.p.r.k from hj.trans_lt b.inside)] at hh
    exact hh
  obtain ⟨h,hpr,hcap⟩ := ha n
  obtain ⟨_,hwin⟩ := hn b.p rfl h j (hj.trans b.inside.le) _ hx
    ⟨fun i hi => hcap i (Nat.lt_succ_of_le (hi.le.trans hj)),
      fun x h₀ _ => hcap j (Nat.lt_succ_of_le hj) x h₀,
      (hcap j (Nat.lt_succ_of_le hj) _ hx).le.trans
        (le_add_of_nonneg_right (sq_nonneg _))⟩ (fun i hi => hpr i (hi.trans_le hj))
  have ht := hwin o (level k) ⟨(threshold_upper h hn').trans hk,level_le k⟩
  unfold j at ht
  simp only [stamp_field (b := b) h.origin,Rows.width_eq] at ht
  refine ht.trans_eq ?_
  change Real.exp (-(c*b.p.i.length*level k^2)) = Real.exp (-(c*level k^2)*b.p.i.length)
  congr 1
  ring

end Critical.Shield.Alarm.Selection