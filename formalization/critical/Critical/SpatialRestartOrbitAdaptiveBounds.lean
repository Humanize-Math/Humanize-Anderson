import Critical.SpatialRestartOrbitBounds
import Critical.SpatialRestartOrbitAdaptiveWindows
import Critical.SpatialRestartOrbitAdaptiveMean

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace Interval
local instance orbitAdaptiveBoundsFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1500000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
local notation "State" => Trajectory.Body

open Trajectory (Rules Chart)

namespace Batch
variable {α B J : ℝ} {d : LocalPlan (α/2)} {s : Seed.Plan d.s.β} {m : Method s.setup}
  {r : Rules} {j : ℕ} {A A' : ℝ}

open Trajectory.Chart MeanPath
variable {u : ℝ}
open Trajectory.Body.Link


open LinearFlow Gauge

variable {R T K δ κ L ξ D U : ℝ}

open Trajectory (StripChain)
variable {γ : ℝ} {q : Plan γ} {e : Method q.setup}
  {F : ℝ → State → Fast} {M N H V : ℝ}

open Trajectory (Slot StripField activeStrip NearLip Ray direction)
local notation "Input" => ℝ × State × State


local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "Modes4" => Grid 4 → (ℕ → Ω) → ℝ
variable {n : ℕ} {w : Input} {a b : ℝ} {C E : ℝ}

variable {γ₁ : ℝ} {q₁ : Plan γ₁} {e₁ : Method q₁.setup}
variable {h : StripRange W φ m B J γ N}
local notation "Point" => StripPoint W φ m B J V N




variable {x y : State} {i : Cutoff}


variable {D₀ : ℝ} {g : Gauge W φ m.half B (scale j)}

variable [StandardBorelSpace Ω] [Nonempty Ω]

theorem AdaptiveBounds.points (h : AdaptiveBounds W φ m B γ R T ξ)
    (hfamily : Family m.half) (htiny : d.s.β ≤ 1/100000000)
    (hγ : 2*d.s.β ≤ γ) (hu : γ ≤ 1/1000) (ht : 0 < T) (hd : δ < 1/200) (hd₀ : 0 ≤ δ)
    (hterm : TerminalWindows W φ m.half B R T κ)
    (hB : 0 < B) (hT : TalentiSharpSobolev4) (hR : 0 ≤ R)
    (hclip : OffBall.Clipping W φ (crudePrice m.half+2) (B/2))
    (hcore : ∀ᶠ H in atTop, ∀ᶠ J in atTop, ∀ᶠ N in atTop, Core W φ m.half B J H N)
    (hmass : MassWindows W φ m.half B R T κ)
    (hδ : 0 < δ) (hξ : 0 < ξ) (hξ' : ξ ≤ 1/4) :
    ∃ D K, 0 < D ∧ 1 ≤ K ∧ PointBounds W φ m B γ R T K δ D ξ := by
  have hp := half_pos s.beta
  obtain ⟨P₀,hP⟩ := Meter.leading_bounds.exists
  obtain ⟨H,hH',hPH⟩ := (Meter.leading_bounds.and (eventually_ge_atTop (2*P₀/(d.s.β/2)))).exists
  have hH := hH'.1
  have hPH' : 2*P₀ ≤ d.s.β/2*H := by rw [mul_comm _ H];exact (div_le_iff₀ hp).mp hPH
  let V₀ := max H 102401
  let D := max (2*H) Meter.shellConstant
  have hD₁ : 2*H ≤ D := le_max_left _ _
  have hD₂ : Meter.shellConstant ≤ D := le_max_right _ _
  have hD : 0 < D := by linarith only [hD₁,hH]
  obtain ⟨C₂,hct⟩ := Meter.control_exists hD
  let K := 2*max 1 (max (Meter.capacity H) (C₂*(1+Meter.capacity H)))
  have hK : 1 ≤ K/2 ∧ Meter.capacity H ≤ K/2 ∧ C₂*(1+Meter.capacity H) ≤ K/2 := by
    unfold K
    rw [mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)]
    exact ⟨le_max_left _ _,(le_max_left _ _).trans (le_max_right _ _),
      (le_max_right _ _).trans (le_max_right _ _)⟩
  refine ⟨D,K,hD,by linarith only [hK.1],?_⟩
  intro D₀ h₀
  obtain ⟨C,hC,hshort⟩ := hterm D₀ h₀
  obtain ⟨E,hE,hm⟩ := hmass D₀ h₀
  have hb : d.s.β/2 ≤ 1/100000000 := (half_le_self s.beta.le).trans htiny
  have hheat : 0 ≤ heatCost := by unfold heatCost; positivity
  obtain ⟨a₀,ha₀,hready⟩ := Room.motion_ready W φ m.half hfamily.profiles B hξ
    (by linarith only [hξ'])
  obtain ⟨a₁,ha₁,hmean⟩ := Meter.mean_windows (half_pos hp) hheat hξ hξ' hd
  obtain ⟨β₀,hβ₀,href⟩ := Meter.reference_windows (half_pos hp) hheat
  obtain ⟨J,h₀',hTJ,hobs,hlift,hfold,htp,hang,hfree,hJ,hE',hsp⟩ :=
    ((h D₀ h₀).and ((eventually_gt_atTop T).and
    ((Room.ordinary_windows W φ m.half hfamily hB hT hR).and
    ((Room.evidence_windows W φ m.half hfamily hB hT (R:=R)).and
    ((Room.fold_windows W φ m.half hfamily hB hT (R:=R)).and
    ((Room.turn_prices W φ m.half hfamily hB hT (R:=R)).and
    ((Room.angle_windows W φ m.half hfamily hB hT hR).and
    ((free_levels hclip hcore R).and ((eventually_gt_atTop (800:ℝ)).and
    ((eventually_gt_atTop E).and (Room.span_columns W φ m.half hfamily hB hT R hξ))))))))))).exists
  obtain ⟨C₀,Z₀,θ₁,rates,hreplay⟩ := replay_windows W φ m.half B J
  obtain ⟨α₀,hα₀,hcols⟩ := hsp
  obtain ⟨C₁,α₁,f,hf₁,hf₂,hC₁,hα₁,hk,K₀,A₀,hK₀,hA₀,h₁⟩ := h₀' (min β₀ (min α₀ (min a₀ a₁)))
    (lt_min hβ₀ (lt_min hα₀ (lt_min ha₀ ha₁)))
  have hmin := hk.trans (min_le_right _ _)
  have hmin' := hmin.trans (min_le_right _ _)
  have had := Meter.MeanWindow.adaptive (β:=d.s.β/2/2) (B:=heatCost) (δ:=δ)
    (show 0 ≤ C₁ by linarith only [hC₁]) hα₁ hξ (show 0 < ξ/100000 by positivity)
    (by linarith only [hξ])
  obtain ⟨n₁,hcol⟩ := eventually_atTop.mp
    ((hcols α₁ hα₁ (hmin.trans (min_le_left _ _)) C₁ hC₁).and
      ((hready α₁ hα₁ (hmin'.trans (min_le_left _ _)) C₁ hC₁).and
        ((hmean α₁ hα₁ (hmin'.trans (min_le_right _ _)) C₁ hC₁).and (href.and had))))
  obtain ⟨n₂,hmar⟩ := eventually_atTop.mp ((Meter.margins (d.s.β/2) hδ hξ
    (by linarith only [hξ']) hH hD₁ hD₂).and ((eventually_ge_atTop (1/(d.s.β/2/2))).and
      (Tangent.Origin.grows.eventually (eventually_ge_atTop (max 1 (max (2*H^5) H))))))
  have hs₀ : Tendsto (fun j => 1/Real.sqrt (scale j)) atTop (𝓝 0) := by
    simpa only [one_div,Pi.inv_apply,Function.comp_def,Real.sqrt_inv,Real.sqrt_zero] using
      scale_tendsto.inv_tendsto_atTop.sqrt
  have hs' := hs₀.eventually (ge_mem_nhds (show 0 < (d.s.β/2)/2048 by positivity))
  have hli₀ := hlift f hf₁ C₁ (by linarith only [hC₁])
  have hp₀ := htp f hf₁ C₁ (by linarith only [hC₁])
  have hfo₀ := hfold f hf₁ C₁ (by linarith only [hC₁])
  obtain ⟨n,hf⟩ := eventually_atTop.mp ((origin_at_base W φ m.half B J hb).and
    ((Tangent.Origin.grows.eventually (eventually_ge_atTop (64*(J+40)))).and
    ((Tangent.Origin.grows.eventually (eventually_ge_atTop (320*R))).and
    (Tangent.Cubic.Feed.wide.and (hobs.and ((Room.reflected_laws W φ m.half B).and
    ((hli₀.and (hfo₀.and (hp₀.and hang))).and
      (Real.tendsto_log_atTop.eventually (eventually_ge_atTop (100:ℝ))))))))))
  obtain ⟨n₃,hrotate⟩ := eventually_atTop.mp
    ((Tangent.Cubic.Feed.Scalar.RotatingSize.eventually H hK₀ hA₀).and
      ((Tangent.Origin.grows.eventually (eventually_ge_atTop (8*V₀^6))).and
      ((Tangent.Origin.grows.eventually (eventually_ge_atTop (6*H))).and
        (scalar_at_base W φ m.half hfamily.profiles B J hb))))
  have hall : ∀ᶠ j in atTop, ∀ {N : ℝ}, N ≤ scale j → scale j ≤ 2*N →
      ∀ g : Gauge W φ m.half B (scale j), PointSection g γ N R T D₀ K δ D ξ := by
    filter_upwards [scale_tendsto.eventually (eventually_ge_atTop (2*n₃)),
      scale_tendsto.eventually (eventually_ge_atTop (2*n₁)),
      scale_tendsto.eventually (eventually_ge_atTop (2*n₂)),
      scale_tendsto.eventually (eventually_ge_atTop (Real.log 32)),
      scale_tendsto.eventually (Room.source_windows W φ m.half B),
      pin_windows hp hξ,shape_windows hp hξ,scale_tendsto.eventually hfree,hm,
      scale_tendsto.eventually hreplay,hs',h₁,scale_tendsto.eventually (eventually_ge_atTop (2*n)),
      scale_tendsto.eventually (first_windows B D₀),scale_tendsto.eventually
        (Trajectory.Body.Link.sufficient D₀ T),scale_tendsto.eventually (eventually_ge_atTop (800:ℝ)),
      scale_tendsto.eventually (eventually_ge_atTop J),hshort,
      scale_tendsto.eventually (probe_switch_rates W φ m.half B C₁ f hfamily.profiles
        (by linarith only [hb]) hf₁ hf₂),
      scale_tendsto.eventually (Tangent.Cubic.Feed.early hp),
      scale_tendsto.eventually (Room.mass_switch_laws W φ m.half B),
      scale_tendsto.eventually (Tangent.Cubic.Feed.early (show 0 < d.s.β/2/4 by positivity))]
      with j hw₃ hw₁ hw₂ hlog' hsource hpin hshape hF hmass' hrep hsm h₂ h₃ h₄ h₅ h₆ h₇ h₈ ⟨htl,h₉⟩ he₁ hms he₀ N hl hm g a b e hv
    obtain ⟨he,hx,hs,hwide,ho,hfl,⟨hli,hfo,hp₁,hang₀⟩,hlog⟩ := hf N (by linarith only [hm,h₃])
    obtain ⟨hsz,hpw,hn₆,hbase⟩ := hrotate N (by linarith only [hm,hw₃])
    have hN := hwide.1
    have hn := zero_le_one.trans hN
    have hy : -(scale j)/100 ≤ -γ*N := by
      linarith only [mul_le_mul_of_nonneg_right hu hn,hl,hn]
    have hbound : -γ*N ≤ -(2*(d.s.β/2))*scale j := by
      linarith only [mul_le_mul_of_nonneg_right hγ hn,mul_le_mul_of_nonneg_left hm s.beta.le]
    have hy' : -γ*N ≤ 0 := mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (by linarith only [s.beta,hγ])) hn
    have hy₁ : -(scale j)+Real.log 32/2 ≤ -γ*N := by
      linarith only [hlog',hl,hn,mul_le_mul_of_nonneg_right hu hn]
    have hy₂ : -γ*N ≤ -(d.s.β/2)*scale j := hbound.trans
      (mul_le_mul_of_nonneg_right (by linarith only [hp]) (scale_pos j).le)
    have hy₀ : -(scale j) ≤ -γ*N := by linarith only [hy,scale_pos j]
    obtain ⟨hc₁,hc₂,hc₃,hc₄,hc₅⟩ := hcol N (by linarith only [hw₁,hm])
    obtain ⟨hmargin,hcost,hmax⟩ := hmar N (by linarith only [hw₂,hm])
    obtain ⟨hroot,_,h₁₂⟩ := show 1 ≤ Tangent.Origin.root N ∧
        2*H^5 ≤ Tangent.Origin.root N ∧ H ≤ Tangent.Origin.root N from by
      simpa only [max_le_iff] using hmax
    have hh := zero_lt_one.trans_le hN
    have hl₀ : α₁/N^(ξ/100000) ≤ α₁ :=
      div_le_self hα₁.le (Real.one_le_rpow hN (by positivity))
    exact (h₂ hl hm g a b e hv).points (hβ:=hb) he hfamily.moving hy hy' hTJ
      e h₅ ht h₄ hN hl hv hd hx (h₈ g).2 hC (h₈ g).1 h₉ hbound h₇ h₆ hwide he₁ hms ho
      he₀ hR hs hfl hd₀ hli hfo hang₀ hlog hp₁ htl hf₁
      hP hH' hPH' (hn₆.trans (le_self_pow₀ hroot (by decide : (2:ℕ) ≠ 0)))
      (le_max_left _ _) (le_max_right _ _) hpw hbase hsz
      (h₁₂.trans (le_self_pow₀ hroot (by decide : (75:ℕ) ≠ 0)))
      hcost hsm (hF g) (g.strip_shot hy₀ hy₂) hy₁ hm hJ hξ
      (shape_frequency hy₂ (hpin N hm).frequency) (hmass' g) hE hE' (hrep g).some
      (Room.SpanColumns.decrease hc₁ hN hl₀) (Room.MotionReady.decrease hc₂ (by positivity) hl₀)
      (hsource g) (hc₅ hc₃) hc₄ (hl₀.trans (hk.trans (min_le_left _ _))) (by linarith only [hC₁])
      (hpin N hm).allowance (hshape N hm).allowance hmargin hct hK.2.1 hK.2.2

  filter_upwards [hall,(tendsto_add_atTop_nat 1).eventually hall] with j h₁ h₂
  have he : scale (j+1) = 2*scale j := (scale_succ j).trans (mul_comm _ _)
  have hl := scale_mono (Nat.le_succ j)
  exact ⟨h₁ le_rfl (hl.trans he.le),h₂ hl he.le⟩

end Batch
end Critical.Shield.Method.Vary
