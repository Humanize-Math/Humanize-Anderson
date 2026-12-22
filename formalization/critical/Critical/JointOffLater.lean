import Critical.JointOffRates

/-! Conditional selection for the retained field at the mesoscopic
cut. The shifted full heat statistic is approximated by a genuinely
independent variable on the old tape outside a shrinking ball. -/
noncomputable section
namespace Critical.Shield.Alarm.OffBall
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method Set
open scoped FixedMass Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 110000

variable {β L B H M : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup}
  {scope : Course (Space Ω) m → Prop} {v : ℕ → Visit (law P : Measure (Space Ω)) scope}
  {A : ℕ → Set (Space Ω)} {κ : ℕ → ℝ} {step : ∀ n, (v n).Retained}

theorem later_exterior (d : Signs v M step) (hr : ∀ n, (v n).p.Origin W φ L B)
    (hp : MovingProbes m) (hl : Tendsto (length v) atTop atTop)
    (hm : Tendsto (margin v) atTop (𝓝 M)) (hM : 0 < M) (hc₀ : MassData step)
    (hH : 0 ≤ H) (hk : Tendsto κ atTop (𝓝 0)) (hs : ∀ n, Shrink W φ (v n) (A n) (κ n)) :
    Exterior (supply P) (length v) H A d.siteX := by
  obtain ⟨α,hα,hα'⟩ := d.limit
  have he : ∀ᶠ n in atTop, d.α n ∈ Set.Icc (α/2) (2*α) :=
    hα'.eventually (Icc_mem_nhds (by linarith) (by linarith))
  obtain ⟨C,hC,h⟩ := ready W φ m L B hα hp
  have hd : ∀ᶠ n in atTop, Ready W φ m (v n).p (d.pos n) C := by
    filter_upwards [hl.eventually h,he] with n hn hen
    exact hn _ (hr n) rfl (d.pos n) hen
  let r (n : ℕ) := (v n).radius
  let a (n : ℕ) := relative C (κ n) (length v n)
  let z (n : ℕ) := (v n).site.z
  choose l hlj y R hR hspace hlocal using fun n => hs n
  have hκ (n) : 0 < κ n := ((hs n).independent 0).choose_spec.1
  have hrel (n) := relative_size hC (hκ n) (v n).p.i.length_pos (v n).radius_pos
  have hpos (n) : 0 < a n := (hrel n).1
  have ha : Tendsto (fun n => 2*a n) atTop (𝓝 0) := by
    simpa only [mul_zero] using (relative_top C hl hk).const_mul 2
  have hper := Visit.period hl (fun n => (hr n).high)
  have ht := fun n => (v n).radius_pos
  have hvar : 0 ≤ variance M := by unfold variance; positivity
  intro j ε hε
  obtain ⟨A₀,hctrl⟩ := control ht hper d.f d.g j
  let ψ := windows ht d.f d.g j
  let g (n : ℕ) := removed ((2*a n)*r n) (y n-z n) (ψ n)
  have hg := hctrl.removed ht (fun n => mul_pos (by norm_num : (0:ℝ) < 2) (hpos n)) ha
    (fun n => y n-z n)
  obtain ⟨h₀⟩ := screened d hr hp hl hm hM hc₀ hctrl
  obtain ⟨h₁⟩ := screened d hr hp hl hm hM hc₀ hg
  have heps : 0 < ε/4 := by positivity
  have hf₀ := cost hl hvar (sq_nonneg _) le_rfl (ε := ε/4) (by simpa using heps) h₀
  have hf₁ := cost hl hvar le_rfl hH (ε := ε/4) (by simpa using heps) h₁
  refine transfer (F := signal d ψ) (G := signal d g) hl hH hε hf₀ hf₁ ?_
  filter_upwards [hd,hctrl.bound,fees hl A₀ hε] with n hn hb he
  let w := mesh (length v n) (r n)
  have hw : 0 < w :=
    mul_pos (Real.rpow_pos_of_pos (v n).p.i.length_pos _) (v n).radius_pos
  have hu := mul_pos (hpos n) (v n).radius_pos
  have hi := (step n).prior.trans_lt (v n).inside
  have he' : ‖ψ n‖*fee (length v n) (r n) ≤ ε/4 :=
    (mul_le_mul_of_nonneg_right hb (show 0 ≤ fee (length v n) (r n) from
      mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (v n).p.i.length_pos.le _))).trans
      (he (v n).radius_pos)
  let H : Replay W φ m (v n).p (step n).k (mul_pos (d.pos n) (v n).positive)
      (step n).effective (C*length v n*w) (fee (length v n) (r n)) :=
    Classical.choice (hn _ hi hw (step n).start (step n).next.le (step n).stage)
  have hξ := H.proxied hi ((hlj n).trans (v n).inside) hu (hR n)
    ((hspace n).trans (hrel n).2.2) (hrel n).2.1 (hlocal n) (z n) (ψ n) he'
  have heq : H.price (ψ n) (z n) = fun ω => d.siteX n ω j :=
    H.exact_pair _ _ _
  rw [heq,← mul_assoc] at hξ
  exact hξ

end Critical.Shield.Alarm.OffBall

