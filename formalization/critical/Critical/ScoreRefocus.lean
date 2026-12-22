import Critical.ScoreCenter

/-! Failure centers are selected after seeing the sample, but the
compact smooth observations for norm recovery are made at the
original, deterministic observation center. -/
noncomputable section
namespace Critical.Shield.Alarm.Selection
open FixedMass PAM4D MeasureTheory Modes Readout Seed Filter Set
open scoped ENNReal FixedMass ComplexConjugate InnerProductSpace Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
set_option maxHeartbeats 420000

def focus {b : Window} {δ : ℝ} (p : Ray b δ) : Window := { b with z := p.y }

def refocus {b : Window} {δ : ℝ} (p : Ray b δ) : Ray (focus p) δ :=
  ⟨p.y, by change dist p.y p.y ≤ _; rw [dist_self]; positivity, p.low⟩

variable {b : ℕ → Window} {δ B H J : ℝ} {e : EuclideanRealL2}
  {p : ∀ n, Ray (b n) (4/3*δ)} {hb : 0 ≤ B} {d : Direct.List}

theorem shift_norm (h : Rays p e) {f : EuclideanRealL2}
    (hu : Rays (b := fun n => focus (p n)) (fun n => refocus (p n)) f) : ‖e‖^2 ≤ ‖f‖^2 := by
  apply norm_le_of_form h
  intro s hs
  have ht := fun n => mul_pos hs (b n).pos
  have hr : Tendsto (fun n => s*(b n).t/(b n).t) atTop (𝓝 s) :=
    tendsto_const_nhds.congr' (.of_forall fun n => (mul_div_cancel_right₀ _ (b n).pos.ne').symm)
  have he : ⟪e,rareEuclideanCorrection hs e⟫_ℝ = ⟪f,rareEuclideanCorrection hs f⟫_ℝ :=
    tendsto_nhds_unique (h.corr ht hs hr) (hu.corr ht hs hr)
  rw [he]
  exact dual_norm _ hs

def Defeat (hb : 0 ≤ B) (d : Direct.List) (p : ∀ n, Ray (b n) (4/3*δ))
    (H : ℝ) :=
  Misses (b := fun n => focus (p n)) hb d (fun n => refocus (p n)) H

theorem Defeat.sub (a : Defeat hb d p H) {r : ℕ → ℕ} (hr : StrictMono r) :
    Defeat (b := b ∘ r) hb d (fun n => p (r n)) H :=
  Misses.sub a hr

theorem Defeat.exclude (a : Defeat hb d p H) (h : Rays p e)
    (hu : 1 ≤ J*‖e‖^2) (hj : 0 ≤ J) (hH : 0 ≤ H) (hl : J*(8*δ*(2*H+1)) < 1) : False := by
  obtain ⟨G,hg,hG,ha⟩ := h.matrix
  have hx : Misses (b := fun n => focus (p n)) hb d (fun n => refocus (p n)) H := a
  obtain ⟨ρ,f,hρ,hf⟩ := extract_rays (p := fun n => refocus (p n)) h.period hx.width
    hg hG ha h.reality
  have he := hu.trans (mul_le_mul_of_nonneg_left (shift_norm (h.sub hρ) hf) hj)
  exact (hx.sub hρ).exclude hf he hj hH hl

end Critical.Shield.Alarm.Selection

