import Critical.AnnulusBallShield


noncomputable section
namespace Critical.Shield.Alarm.OffBall
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method Set
open scoped FixedMass Topology
local instance annularBallProxyInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 110000

variable {β L B H M : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup}
  {scope : Course (Space Ω) m → Prop} {v : ℕ → Visit (law P : Measure (Space Ω)) scope}
  {A : ℕ → Set (Space Ω)} {κ : ℕ → ℝ} {step : ∀ n, (v n).Retained}


theorem Replay.free_proxy {D E t u : ℝ} {a : Course (Space Ω) m}
    {k : ℕ} {ht : 0 < t} {V : Space Ω → UnitTorusOperator}
    (h : Replay W φ m a k ht V D E)
    {A : Set (Space Ω)} {y : UnitTorus} (hu : 0 < u) (hp : D ≤ u/2)
    (ha : m.padding φ a.i a.r k ≤ u → ∀ T,
      m.localized W φ a.i a.r k (Metric.ball y (3*u))ᶜ T → IndepSet A T (supply P))
    (z : UnitTorus) (ψ : Test) {ε : ℝ} (he : ‖ψ‖*E ≤ ε/4) :
    Proxy (supply P) A (h.price ψ z)
      (centeredKernelStatistic (supply P) (physicalFullKernelCellPairing ht V ψ univ))
      (centeredKernelStatistic (supply P)
        (physicalFullKernelCellPairing ht V (removed (2*u) (y-z) ψ) univ)) ε := by
  have hu' := half_le_self hu.le
  let Y := h.proxy ψ u y z
  have hy : Measurable Y := h.proxy_measurable _ _ _ _
  let C := (Metric.ball y (3*u))ᶜ
  have hb : m.localized W φ a.i a.r k C {ω | ε < |Y (wipe u y (m.data W φ a.i a.r k ω))|} := by
    refine ⟨{b | ε < |Y (wipe u y b)|},
      measurableSet_lt measurable_const (hy.comp (wipe_measurable u y k)).abs,rfl,?_⟩
    intro b b' h₀ hh
    have hh' : wipe u y b = wipe u y b' :=
      funext fun l => ContinuousMap.ext fun x => wipe_local hu h₀ l x
    change ε < |Y (wipe u y b')|
    rw [← hh']
    exact hh
  have hh := ha (h.margin.trans (hp.trans hu')) _ hb
  exact ⟨_,_,h.shifted ψ z,h.shifted _ z,hh,
    fun ω => (h.proxy_bound hu (hp.trans hu') y z ψ ω).trans he⟩

theorem shield_later_exterior (d : Signs v M step) (hr : ∀ n, (v n).p.Origin W φ L B)
    (hp : MovingProbes m) (hl : Tendsto (length v) atTop atTop)
    (hm : Tendsto (margin v) atTop (𝓝 M)) (hM : 0 < M) (hc₀ : MassData step)
    (hH : 0 ≤ H) (hk : Tendsto κ atTop (𝓝 0)) (hs : ∀ n, Shielded W φ (v n) (A n) (κ n)) :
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
  choose y hK h₀' hlocal using fun n => hs n
  have hκ (n) : 0 < κ n := hK n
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
  have hξ := H.free_proxy hu (hrel n).2.1
    (hlocal n _ (step n).prior _ ((hrel n).2.2.trans (half_le_self hu.le)))
    (z n) (ψ n) he'
  have heq : H.price (ψ n) (z n) = fun ω => d.siteX n ω j :=
    H.exact_pair _ _ _
  rw [heq,← mul_assoc] at hξ
  exact hξ

end Critical.Shield.Alarm.OffBall


