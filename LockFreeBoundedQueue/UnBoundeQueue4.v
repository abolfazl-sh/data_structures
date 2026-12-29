From iris.heap_lang Require Import lang proofmode notation.
From iris.base_logic.lib Require Export invariants.
From iris.algebra Require Import list agree gset lib.frac_auth.
From iris.base_logic.lib Require Import own.
From iris.bi.lib Require Import fixpoint_mono.
From iris.algebra.lib Require Import excl_auth.

Section UnboundedQueue.

Set Printing Depth 1000.

Context `{!heapGS Σ}.
Context `{!inG Σ (authR (gsetUR loc))}.
Context `{!inG Σ (frac_authR (agreeR (listO valO)))}.

Let M := nroot .@ "queue".

Definition node : val :=
  λ: "value",
    let: "cell" := AllocN #2 "value" in
    "cell" +ₗ #1 <- NONE;;
    "cell".

Definition queue : val :=
  λ: <>,
    let: "n" := node #0 in
    let: "head" := ref "n" in
    let: "tail" := ref "n" in
    ("head", "tail").

Definition enq : val :=
  λ: "value" "queue",
    let: "n" := node "value" in
    let: "tail" := Snd !"queue" in
    (rec: "insert" <> :=
      let: "last" := !"tail" in
      let: "next" := !("last" +ₗ #1) in
      if: "last" = !"tail" then
        match: "next" with
          NONE =>
            if: CAS ("last" +ₗ #1) "next" (SOME "n") then
              CAS "tail" "last" "n";; #()
            else "insert" #()
        | SOME "l" =>
            CAS "tail" "last" "l";;
            "insert" #()
        end
      else "insert" #()) #().

Definition deq : val :=
  rec: "deq" "queue" :=
    let: "head" := Fst ! "queue" in
    let: "tail" := Snd ! "queue" in
    let: "first" := !"head" in
    let: "last" := !"tail" in
    let: "next" := !("first" +ₗ #1) in
    if: "first" = ! "head" then
      if: "first" = "last" then
        match: "next" with
          NONE => NONE
        | SOME "n" =>
            CAS "tail" "last" "n";;
            "deq" "queue"
        end
      else
        match: "next" with
          NONE => "deq" "queue"
        | SOME "n" =>
            let: "v" := !"n" in
            if: CAS "head" "first" "n" then SOME "v" else "deq" "queue"
        end
    else "deq" "queue".


Record Qgnames := {
  γ_Abst : gname;
  γ_Head : gname;
  γ_Tail : gname;
  γ_Last : gname;
}.

Definition Reach (φ : loc -> loc -> iProp Σ) (n m : loc) : iProp Σ :=
  ∃ v : val, n ↦□ v ∗
  (⌜n = m⌝ ∨ ∃ p : loc, (n +ₗ 1) ↦□ SOMEV #p ∗ φ p m).

Lemma Reach_mono : ∀ φ ψ,
  □ (∀ n m, φ n m -∗ ψ n m) -∗ ∀ n m , Reach φ n m -∗ Reach ψ n m.
Proof.
  iIntros (φ ψ) "HNM".
  iIntros (n m) "HR".
  rewrite /Reach.
  iDestruct "HR" as (v) "[#Hn [%Heq | Hex]]".
  - iExists v. iFrame "Hn". iLeft. done.
  - iDestruct "Hex" as (p) "[Hnext Hφ]".
    iExists v. iFrame "Hn". iRight. iExists p. iFrame. iApply "HNM". done.
Qed.

Print uncurry.

Definition Reach' : ((loc * loc) -> iProp Σ) -> (loc * loc) -> iProp Σ :=
  uncurry ∘ Reach ∘ curry.

Print BiMonoPred.
Print NonExpansive.
Print Proper.

Instance bimonopred_reach : BiMonoPred Reach'.
Proof.
  split.
  - iIntros (Φ Ψ HNEΦ HNEΨ) "#HΦΨ".
    iIntros ([x_n x_m]) "HReach'".
    iApply Reach_mono; last done.
    iModIntro.
    iIntros (x_n' x_m') "HΦ".
    by iApply "HΦΨ".
  - solve_proper.
Qed.

Definition reach n m := bi_least_fixpoint Reach' (n, m).

Notation "n ⤳ m" := (reach n m)
  (at level 20, format "n ⤳ m") : bi_scope.

Definition Phi_pers (p : prodO locO locO) : iProp Σ :=
  <pers> bi_least_fixpoint Reach' p.

Local Instance Phi_pers_ne : NonExpansive Phi_pers.
Proof. solve_proper. Qed.

Global Instance reach_persistent x y : Persistent (x ⤳ y).
Proof.
  rewrite /Persistent.
  iIntros "Hx_reach_y".
  iPoseProof (least_fixpoint_iter _ Phi_pers with "[] Hx_reach_y") as "H"; last by iApply "H".
  clear x y.
  iModIntro.
  iIntros ([x y]) "HpersIH".
  rewrite /Reach'. rewrite /Reach. rewrite /Phi_pers (least_fixpoint_unfold Reach' (x, y)).
  rewrite {2}/Reach' /Reach /curry /=.
  iDestruct "HpersIH" as (v) "[#Hx H]".
  iDestruct "H" as "[%Heq | H]".
  - iExists v.
    iModIntro.
    iFrame "#".
    iLeft.
    done.
  - iExists v.
    iDestruct "H" as (p) "[#Hp #HR]".
    iModIntro.
    iSplit; first by iExact "Hx".
    iRight. iExists p. iSplit; done.
Qed.

Lemma reach_case : ∀ x_n x_m,
  x_n ⤳ x_m -∗
  (⌜x_n = x_m⌝ ∨ ∃ x_p : loc, (x_n +ₗ 1) ↦□ SOMEV #x_p ∗ x_p ⤳ x_m).
Admitted.

Lemma reach_one_step (x y : loc) (vx vy : val) :
  x ↦□ vx -∗
  y ↦□ vy -∗
  (x +ₗ 1) ↦□ InjRV #y -∗
  x ⤳ y.
Admitted.

Lemma reach_to_is_node : ∀ x_n x_m, x_n ⤳ x_m -∗ ∃ w, x_m ↦□ w.
Admitted.

Lemma reach_from_is_node : ∀ x_n x_m, x_n ⤳ x_m -∗ ∃ w, x_n ↦□ w.
Admitted.

Fixpoint isVals (xs : list loc) (vs : list val) : iProp Σ :=
  match xs, vs with
  | [], [] => True
  | x :: xs', w :: vs' => x ↦□ w ∗ isVals xs' vs'
  | _, _ => False
  end.

Global Instance isVals_persistent xs vs : Persistent (isVals xs vs).
Proof. revert vs. induction xs as [|x xs IH]; intros [|w vs]; simpl; apply _. Qed.

Global Instance isVals_timeless xs vs : Timeless (isVals xs vs).
Proof. revert vs. induction xs as [|x xs IH]; intros [|w vs]; simpl; apply _. Qed.

Fixpoint isLL_chain (xs : list loc) : iProp Σ :=
  match xs with
  | [] => True
  | [x] => ∃ w, x ↦□ w
  | x :: ((x' :: xs'') as xs') =>
      (∃ w, x ↦□ w) ∗
      (x' +ₗ 1) ↦□ SOMEV #x ∗
      isLL_chain xs'
  end.

Global Instance isLL_chain_persistent xs : Persistent (isLL_chain xs).
Proof.
  induction xs as [|x [|x' xs']]; apply _.
Qed.

Definition isLL (xs : list loc) : iProp Σ :=
  match xs with
  | [] => True
  | x :: xs' => (x +ₗ 1) ↦ NONEV ∗ isLL_chain xs
  end.

Lemma isLL_and_chain : ∀ xs,
  isLL xs -∗
  isLL xs ∗ isLL_chain xs.
Admitted.

Lemma chain_last_next (ys : list loc) (n x : loc):
  isLL_chain (ys ++ [n; x]) -∗ (x +ₗ 1) ↦□ SOMEV #n.
Admitted.

Definition isLast {A} (x : A) xs := ∃ xs_rest, xs = x :: xs_rest.

Notation "x ⤏ γ" := (own γ (◯ {[x]}))
  (at level 20, format "x  ⤏  γ") : bi_scope.

Notation "γ ↣ x" := (∃s, own γ (● s) ∗ [∗ set] x_m ∈ s, reach x_m x)%I
  (at level 20, format "γ  ↣  x") : bi_scope.

Notation "γ ⤇● xs_v" := (own γ (●F (to_agree xs_v)))
  (at level 20, format "γ  ⤇● xs_v") : bi_scope.

Lemma reach_refl (x : loc) (v : val) :
x ↦□ v -∗ x ⤳ x.
Proof.
Admitted.

Lemma Abs_Reach_Concr: ∀ x_n x_m γ_m,
  x_n ⤏ γ_m -∗
  γ_m ↣ x_m -∗
  x_n ⤳ x_m ∗ γ_m ↣ x_m.
Admitted.

Lemma Abs_Reach_Abs : ∀ x_n x_m γ_m,
  x_n ⤳ x_m -∗ γ_m ↣ x_m ==∗ x_n ⤏ γ_m ∗ γ_m ↣ x_m.
Admitted.

Lemma Abs_Reach_Advance : ∀ (x_m : loc) γ_m (x_o : loc),
  γ_m ↣ x_m -∗
  x_m ⤳ x_o ==∗
  γ_m ↣ x_o ∗ x_o ⤏ γ_m.
Admitted.

Definition queue_invariant (l_head l_tail : loc) (G : Qgnames) : iProp Σ :=
  ∃ xs_v : list val, G.(γ_Abst) ⤇● xs_v ∗
  ∃ (xs xs_queue : list loc) (x_head x_tail x_last : loc),
  ⌜xs = xs_queue ++ [x_head]⌝ ∗
  isLL xs ∗
  ⌜isLast x_last xs⌝ ∗
  isVals xs_queue xs_v ∗
  l_head ↦ #x_head ∗
  l_tail ↦ #x_tail ∗
  G.(γ_Head) ↣ x_head ∗ x_head ⤏ G.(γ_Tail) ∗
  G.(γ_Tail) ↣ x_tail ∗ x_tail ⤏ G.(γ_Last) ∗
  G.(γ_Last) ↣ x_last.

Definition isQueue (v_q : val) (G: Qgnames) : iProp Σ :=
  ∃ l_queue l_head l_tail : loc,
  ⌜v_q = #l_queue⌝ ∗
  l_queue ↦□ (#l_head, #l_tail) ∗
  inv M (queue_invariant l_head l_tail G).

Lemma node_spec (v : val) :
  {{{ True }}}
    node v
  {{{ (n : loc), RET #n; n ↦□ v ∗ (n +ₗ 1) ↦ NONEV }}}.
Proof.
 iIntros (Φ) "_ HΦ".
  wp_lam.
  wp_alloc n as "Hn"; first lia.
  rewrite /= array_cons array_singleton.
  iDestruct "Hn" as "[Hv Hnext]".
  wp_store.
  iMod (pointsto_persist with "Hv") as "#Hv".
  iModIntro.
  iApply "HΦ".
  iFrame "Hv Hnext".
Qed.

Lemma swing_tail (l_head l_tail x_tail x_new : loc) (G : Qgnames) :
  {{{ inv M (queue_invariant l_head l_tail G) ∗ x_tail ⤳ x_new ∗ x_new ⤏ G.(γ_Last) }}}
    CAS #l_tail #x_tail #x_new
  {{{ w, RET w; ⌜w = #true⌝ ∨ ⌜w = #false⌝ }}}.
Admitted.

Lemma enqueue_spec (v_q : val) (v : val) (G : Qgnames) (P Q : iProp Σ) :
  □(∀xs_v, (G.(γ_Abst) ⤇● xs_v ∗ P ={⊤ ∖ ↑M}=∗ ▷ (G.(γ_Abst) ⤇● (v :: xs_v) ∗ Q))) -∗
  {{{ isQueue v_q G ∗ P}}}
    enq v v_q
  {{{ w, RET w; Q }}}.
Proof.
  iIntros "#H".
  iIntros "!>" (Φ) "[Hq HP] HΦ".
  unfold isQueue.
  iDestruct "Hq" as (l_queue l_head l_tail ->) "[#Hq #Hinv]".

  (* let: "n" := node "value" in *)
  unfold enq.
  wp_pures.
  wp_apply node_spec.
  - done.
  - iIntros (n) "[Hn1 Hn2]".

    (* let: "tail" := Snd !"queue" in *)
    wp_let.
    wp_load. 
    wp_pures.

    (* (rec: "insert" <> := *)
    iLöb as "IH".

    (* let: "last" := !"tail" in *)
    wp_bind(! #l_tail)%E.
    iInv "Hinv" as "(%xs_v & HAbst & %xs & %xs_queue & %x_head & %x_tail & %x_last & >%Hxs_eq & HisLL_xs & >%HisLast_xlast & >#Hvals & >Hl_head & >Hl_tail & HγHead_ap_xhead & >#Hxhead_ar_γTail & HγTail_ap_xtail & >#Hxtail_ar_γLast & HγLast_ap_xlast)" "Hclose1".
    wp_load.
    iDestruct (Abs_Reach_Concr with "Hxhead_ar_γTail HγTail_ap_xtail")
      as "[#Hxhead_reach_xtail HγTail_ap_xtail]".
    iAssert (∃ w, x_tail ↦□ w)%I as "#Hxtail_node".
    { by iApply (reach_to_is_node with "Hxhead_reach_xtail"). }
    iMod ("Hclose1" with "[HAbst HisLL_xs Hl_head Hl_tail HγHead_ap_xhead HγTail_ap_xtail HγLast_ap_xlast]") as "_".
    {
      iNext. rewrite /queue_invariant.
      iExists xs_v. iFrame.
      iExists xs_queue.
      iFrame "∗ #".
      iPureIntro. repeat split; done.
    }
    iModIntro.
    wp_let.
    wp_pures.

    (* let: "next" := !("last" +ₗ #1) in *)
    wp_bind(!(#(x_tail +ₗ 1)))%E.
    iInv "Hinv" as "(%xs_v2 & HAbst2 & %xs2 & %xs_queue2 & %x_head2 & %x_tail2 & %x_last2 & >%Hxs_eq2 & HisLL_xs2 & >%HisLast_xlast2 &  >#Hvals2 & >Hl_head2 & >Hl_tail2 & HγHead_ap_xhead2 & >#Hxhead_ar_γTail2 & HγTail_ap_xtail2 & >#Hxtail_ar_γLast2 & HγLast_ap_xlast2)" "Hclose2".
    iAssert (▷ (x_tail ⤳ x_last2 ∗ γ_Last G ↣ x_last2))%I
      with "[HγLast_ap_xlast2]" as "Hc".
    { iNext. iApply (Abs_Reach_Concr with "Hxtail_ar_γLast HγLast_ap_xlast2"). }
    iDestruct "Hc" as "[#Hreach HγLast_ap_xlast2]".
    iAssert (▷ (⌜x_tail = x_last2⌝ ∨
                ∃ p : loc, (x_tail +ₗ 1) ↦□ SOMEV #p ∗ p ⤳ x_last2))%I
      as "#Hcase".
    { iNext. iApply (reach_case with "Hreach"). }
    iDestruct "Hcase" as "[>%Heq | Hex]".

    (* match: "next" with NONE *)
    ++ subst.
       destruct HisLast_xlast2 as [xs_rest Hxs2].
       iEval (rewrite Hxs2) in "HisLL_xs2".
       iDestruct "HisLL_xs2" as "[Hnone #Hchain]".
       wp_load.
       iMod ("Hclose2" with "[HAbst2 Hnone Hl_head2 Hl_tail2 HγHead_ap_xhead2 HγTail_ap_xtail2 HγLast_ap_xlast2]") as "_".
       { iNext. iExists xs_v2. iFrame "HAbst2".
         iExists (xs_queue2 ++ [x_head2]), xs_queue2, x_head2, x_tail2, x_last2.
         iFrame "Hvals2 Hxhead_ar_γTail2 Hxtail_ar_γLast2".
         iFrame.
         iSplit; first done.
         iSplitL "Hnone Hchain".
         - rewrite Hxs2. simpl. iFrame "Hnone Hchain".
         - iPureIntro. by exists xs_rest. }
       iModIntro.
       wp_let.

       (* if: "last" = !"tail" then *)
       wp_bind (! #l_tail)%E.
       iInv "Hinv" as "(%xs_v3 & HAbst3 & %xs3 & %xs_queue3 & %x_head3 & %x_tail3 & %x_last3 & >%Hxs_eq3 & HisLL_xs3 & >%HisLast_xlast3 & >#Hvals3 & >Hl_head3 & >Hl_tail3 & HγHead_ap_xhead3 & >#Hxhead_ar_γTail3 & HγTail_ap_xtail3 & >#Hxtail_ar_γLast3 & HγLast_ap_xlast3)" "Hclose3".
       wp_load.
       iMod ("Hclose3" with "[HAbst3 HisLL_xs3 Hl_head3 Hl_tail3 HγHead_ap_xhead3 HγTail_ap_xtail3 HγLast_ap_xlast3]") as "_".
       { iNext. iExists xs_v3. iFrame "HAbst3".
         iExists xs3, xs_queue3, x_head3, x_tail3, x_last3.
         iFrame "Hvals3 Hxhead_ar_γTail3 Hxtail_ar_γLast3".
         iFrame. iPureIntro. split; done. }
       iModIntro.
       wp_pures.
       case_bool_decide as Heq3; wp_if; last first.

       (* else "insert" #() *)
       { wp_pures. iApply ("IH" with "HP HΦ Hn1 Hn2"). }
       wp_pures.

       (* if: CAS ("last" +ₗ #1) "next" (SOME "n") then *)
       wp_bind (CmpXchg _ _ _).
       iInv "Hinv" as "(%xs_v4 & HAbst4 & %xs4 & %xs_queue4 & %x_head4 & %x_tail4 & %x_last4 & >%Hxs_eq4 & HisLL_xs4 & >%HisLast_xlast4 & >#Hvals4 & >Hl_head4 & >Hl_tail4 & HγHead_ap_xhead4 & >#Hxhead_ar_γTail4 & HγTail_ap_xtail4 & >#Hxtail_ar_γLast4 & HγLast_ap_xlast4)" "Hclose4".
       iAssert (▷ (x_last2 ⤳ x_last4 ∗ γ_Last G ↣ x_last4))%I
         with "[HγLast_ap_xlast4]" as "Hc".
       { iNext. iApply (Abs_Reach_Concr with "Hxtail_ar_γLast HγLast_ap_xlast4"). }
       iDestruct "Hc" as "[#Hreach4 HγLast_ap_xlast4]".
       iAssert (▷ (⌜x_last2 = x_last4⌝ ∨
                   ∃ p : loc, (x_last2 +ₗ 1) ↦□ SOMEV #p ∗ p ⤳ x_last4))%I
         as "#Hcase4".
       { iNext. iApply (reach_case with "Hreach4"). }
       iDestruct "Hcase4" as "[>%Heq4 | Hex4]".
       subst.
       destruct HisLast_xlast4 as [xs_rest4 Hxs4].
       iPoseProof (isLL_and_chain with "HisLL_xs4") as "[HisLL_xs4 #Hchain4]".
       iEval (rewrite Hxs4) in "HisLL_xs4".
       iEval (rewrite Hxs4) in "Hchain4".
       iDestruct "HisLL_xs4" as "[Hnone4 _]".
       wp_cmpxchg_suc.
       iMod (pointsto_persist with "Hnone4") as "#Hx_to_n".
       iMod (pointsto_persist with "Hn1") as "#Hn1'".
       iMod ("H" $! xs_v4 with "[HAbst4 HP]") as "[HAbst_new HQ]"; first by iFrame.
       iDestruct "Hxtail_node" as (w) "#Hw".
       iPoseProof (reach_one_step x_last4 n w v with "Hw Hn1' Hx_to_n") as "#Hreach_n".
       iMod (Abs_Reach_Advance with "HγLast_ap_xlast4 Hreach_n")
         as "[HγLast_ap_n #Hn_ar_γLast]".
       iMod ("Hclose4" with "[Hl_head4 Hl_tail4 Hn2 HAbst_new HγHead_ap_xhead4 HγTail_ap_xtail4 HγLast_ap_n]") as "_".
       { iNext.
         iExists (v :: xs_v4). iFrame "HAbst_new".
         iExists (n :: (xs_queue4 ++ [x_head4])), (n :: xs_queue4), x_head4, x_tail4, n.
         iSplit; first done.
         iSplitL "Hn2".
         { rewrite Hxs4. simpl. iFrame "Hn2".
           iSplit; first (iExists v; iExact "Hn1'").
           iSplit; first iExact "Hx_to_n".
           iExact "Hchain4". }
         iSplit; first (iPureIntro; by exists (xs_queue4 ++ [x_head4])).
         iSplit; first (simpl; iSplit; [iExact "Hn1'" | iExact "Hvals4"]).
         iFrame "Hl_head4 Hl_tail4 HγHead_ap_xhead4 HγTail_ap_xtail4 HγLast_ap_n Hxhead_ar_γTail4 Hxtail_ar_γLast4". }
       iModIntro.
       wp_pures.

       (* CAS "tail" "last" "n";; #() *)
       wp_bind (Snd (CmpXchg _ _ _))%E.
       wp_apply (swing_tail with "[$Hinv $Hreach_n $Hn_ar_γLast]").
       iIntros (r) "_".
       wp_pures.
       iApply ("HΦ" with "HQ").

       (* else "insert" #() *)
       iDestruct "Hex4" as "#Hex4'".
       iAssert (▷ ∃ p : loc, (x_last2 +ₗ 1) ↦□ InjRV #p)%I as "#Hedge".
       { iNext. iDestruct "Hex4'" as (p) "[Hp _]". iExists p. iExact "Hp". }
       iDestruct "Hedge" as (p) "#Hnext4".
       iClear "Hex4'".
       wp_apply wp_cmpxchg_fail; [ | | iFrame "#" | ];
         first done; first solve_vals_compare_safe; iIntros "_".
       iMod ("Hclose4" with "[Hl_head4 Hl_tail4 HAbst4 HisLL_xs4 HγHead_ap_xhead4 HγTail_ap_xtail4 HγLast_ap_xlast4]") as "_".
       { iNext.
         iExists xs_v4. iFrame "HAbst4".
         iExists xs4, xs_queue4, x_head4, x_tail4, x_last4.
         iFrame "Hvals4 Hxhead_ar_γTail4 Hxtail_ar_γLast4".
         iFrame.
         iPureIntro. split; assumption. }
       iModIntro.
       wp_pures.
       iApply ("IH" with "HP HΦ Hn1 Hn2").

    (* match: "next" with SOME "l" *)
    ++ iMod (bi.later_exist_except_0 with "Hex") as (p) "[#Hnext Hrest]".
       wp_load.
       iMod (Abs_Reach_Abs with "Hrest HγLast_ap_xlast2") as "[#Hp_ar_γLast HγLast_ap_xlast2]".
       iMod ("Hclose2" with "[HAbst2 HisLL_xs2 Hl_head2 Hl_tail2 HγHead_ap_xhead2 HγTail_ap_xtail2 HγLast_ap_xlast2]") as "_".
       { iNext.
         iExists xs_v2. iFrame "HAbst2".
         iExists xs2, xs_queue2, x_head2, x_tail2, x_last2.
         iFrame "Hvals2 Hxhead_ar_γTail2 Hxtail_ar_γLast2".
         iFrame.
         iPureIntro. split; assumption. }
       iModIntro.
       wp_let.
       wp_pures.

       (* if: "last" = !"tail" then *)
       wp_bind (! #l_tail)%E.
       iInv "Hinv" as "(%xs_v3 & HAbst3 & %xs3 & %xs_queue3 & %x_head3 & %x_tail3 & %x_last3 & >%Hxs_eq3 & HisLL_xs3 & >%HisLast_xlast3 & >#Hvals3 & >Hl_head3 & >Hl_tail3 & HγHead_ap_xhead3 & >#Hxhead_ar_γTail3 & HγTail_ap_xtail3 & >#Hxtail_ar_γLast3 & HγLast_ap_xlast3)" "Hclose3".
       wp_load.
       iMod ("Hclose3" with "[HAbst3 HisLL_xs3 Hl_head3 Hl_tail3 HγHead_ap_xhead3 HγTail_ap_xtail3 HγLast_ap_xlast3]") as "_".
       { iNext. iExists xs_v3. iFrame "HAbst3".
         iExists xs3, xs_queue3, x_head3, x_tail3, x_last3.
         iFrame "Hvals3 Hxhead_ar_γTail3 Hxtail_ar_γLast3".
         iFrame. iPureIntro. split; assumption. }
       iModIntro.
       wp_pures.
       case_bool_decide as Heq3; wp_if; last first.

       (* else "insert" #() *)
       { wp_pures. iApply ("IH" with "HP HΦ Hn1 Hn2"). }

       (* CAS "tail" "last" "l";; *)
       wp_pures.
       iDestruct "Hxtail_node" as (w) "#Hw".
       iDestruct "Hrest" as "#Hrest".

       iDestruct (reach_from_is_node with "Hrest") as (w2) "#Hw2".
       iPoseProof (reach_one_step x_tail p w w2 with "Hw Hw2 Hnext") as "#Hxtail_reach_p".
       wp_apply (swing_tail with "[$Hinv $Hxtail_reach_p $Hp_ar_γLast]").
       iIntros (r) "_".
       wp_pures.

       (* "insert" #() *)
       iApply ("IH" with "HP HΦ Hn1 Hn2").
Qed.

Lemma dequeue_spec v_q (G : Qgnames) (P : iProp Σ) (Q : val -> iProp Σ):
  □(∀xs_v, (G.(γ_Abst) ⤇● xs_v ∗ P
              ={⊤ ∖ ↑M}=∗
              ▷ (( ⌜xs_v = []⌝ ∗ G.(γ_Abst) ⤇● xs_v ∗ Q NONEV) ∨
              (∃v xs_v', ⌜xs_v = xs_v' ++ [v]⌝ ∗ G.(γ_Abst) ⤇● xs_v' ∗ Q (SOMEV v)))
            )
   )
  -∗
  {{{ isQueue v_q G ∗ P }}}
    deq v_q
  {{{ w, RET w; Q w }}}.
Proof.
  iIntros "#Hvs" (φ) " !> [#Hq HP] Hφ".
  unfold isQueue.
  iDestruct "Hq" as (l_queue l_head l_tail) "[%Hvq [Hlq Hinv]]".
  unfold deq.
  wp_pures.
  iLöb as "IH".
  rewrite  Hvq.
  wp_load.
  wp_pures.
  wp_load.
  wp_pures.
  wp_bind(! #l_head)%E.

  iInv "Hinv" as "(%xs_v & HγAbst & %xs & %xs_queue & %x_head & %x_tail & %x_last & >%Hxs_eq & HisLL_xs & >%HisLast_xlast & >#Hvals & >Hl_head & >Hl_tail & HγHead_ap_xhead & >#Hxhead_ar_γTail & HγTail_ap_xtail & >#Hxtail_ar_γLast & HγLast_ap_xlast)"  "Hclose".
  wp_load.
  iDestruct (Abs_Reach_Concr with "Hxhead_ar_γTail HγTail_ap_xtail") as "[#Hht HγTail_ap_xtail]".
  iDestruct (reach_from_is_node with "Hht") as (w) "#Hxhead_node".
  iPoseProof(reach_refl with "Hxhead_node") as "#Hrefl".
  iMod (Abs_Reach_Abs with "Hrefl HγHead_ap_xhead") as "[#Hxhead_γHead HγHead_ap_xhead]".
  iMod("Hclose" with "[HγAbst HisLL_xs Hl_head Hl_tail HγHead_ap_xhead HγTail_ap_xtail HγLast_ap_xlast]" ) as "_".
  {
    iNext. 
    unfold queue_invariant.
    iExists xs_v.
    iFrame.
    iExists xs_queue.
    iFrame "∗ #".
    iPureIntro.
    split; done.

  }
  iModIntro.
  wp_let.

  wp_bind(! #l_tail)%E.
  iInv "Hinv" as "(%xs_v2 & HγAbst2 & %xs2 & %xs_queue2 & %x_head2 & %x_tail2 & %x_last2 & >%Hxs_eq2 & HisLL_xs2 & >%HisLast_xlast2 & >#Hvals2 & >Hl_head2 & >Hl_tail2 & HγHead_ap_xhead2 & >#Hxhead_ar_γTail2 & HγTail_ap_xtail2 & >#Hxtail_ar_γLast2 & HγLast_ap_xlast2)"  "Hclose2".
  wp_load.
  iMod("Hclose2" with "[HγAbst2 HisLL_xs2 Hl_head2 Hl_tail2 HγHead_ap_xhead2 HγTail_ap_xtail2 HγLast_ap_xlast2]" ) as "_".
  {
    iNext.
    unfold queue_invariant.
    iExists xs_v2.
    iFrame.
    iExists xs_queue2.
    iFrame "∗ #".
    iPureIntro.
    split; done.
  }
  iModIntro.
  wp_let.
  wp_pures.
  wp_bind(! #(x_head +ₗ 1))%E.
  iInv "Hinv" as "(%xs_v3 & HγAbst3 & %xs3 & %xs_queue3 & %x_head3 & %x_tail3 & %x_last3 & >%Hxs_eq3 & HisLL_xs3 & >%HisLast_xlast3 & >#Hvals3 & >Hl_head3 & >Hl_tail3 & HγHead_ap_xhead3 & >#Hxhead_ar_γTail3 & HγTail_ap_xtail3 & >#Hxtail_ar_γLast3 & HγLast_ap_xlast3)"  "Hclose3".
    iAssert (▷ (x_head ⤳ x_head3 ∗ γ_Head G ↣ x_head3))%I with "[HγHead_ap_xhead3]" as "[#H13 HγHead_ap_xhead3]".
  {iNext. iApply (Abs_Reach_Concr with "Hxhead_γHead HγHead_ap_xhead3"). }
  iAssert(▷ ((⌜x_head = x_head3⌝) ∨ (∃ v : loc, (x_head +ₗ 1) ↦□ SOMEV #v ∗ v ⤳ x_head3)))%I as "Hcase3".
  {
    iNext. iApply(reach_case with "H13").
  }
  iDestruct "Hcase3" as "[>%Heq | Hneq]".
  + subst.
  destruct xs_queue3 as [|x rest]; simpl.
    - iDestruct "HisLL_xs3" as "[Hhead3next #Hhead3]".
    wp_load.
    iMod("Hclose3" with "[HγAbst3 Hhead3next Hhead3 Hl_head3 Hl_tail3 HγHead_ap_xhead3 HγTail_ap_xtail3 HγLast_ap_xlast3]" ) as "_".
    {iNext. unfold queue_invariant.
      iExists xs_v3.
      iFrame.
      iExists [x_head3], [].
      iFrame "∗ #".
      iPureIntro.
      split.
      + reflexivity.
      + simpl in HisLast_xlast3.
      done.
    }
    iModIntro.
    wp_let. 
    wp_bind(! #l_head)%E.
    iInv "Hinv" as "(%xs_v4 & HγAbst4 & %xs4 & %xs_queue4 & %x_head4 & %x_tail4 & %x_last4 & >%Hxs_eq4 & HisLL_xs4 & >%HisLast_xlast4 & >#Hvals4 & >Hl_head4 & >Hl_tail4 & HγHead_ap_xhead4 & >#Hxhead_ar_γTail4 & HγTail_ap_xtail4 & >#Hxtail_ar_γLast4 & HγLast_ap_xlast4)"  "Hclose4".
    wp_load.
    iMod("Hclose4" with "[HγAbst4 HisLL_xs4 Hl_head4 Hl_tail4 HγHead_ap_xhead4 HγTail_ap_xtail4 HγLast_ap_xlast4]" ) as "_".
    {
      iNext. unfold queue_invariant.
      iExists xs_v4.
      iFrame.
      iExists xs_queue4.
      iFrame "∗ #".
      iPureIntro.
      done.
    }
    iModIntro.
    wp_pures.
    case_bool_decide as Heq4.
    wp_pures.
    case_bool_decide as Heq4'.
    ++ wp_pures.
      iModIntro.
      admit. 
    ++ wp_pures. iApply("IH" with "HP Hφ").
    ++ wp_pures. iApply("IH" with "HP Hφ").
    - iAssert(▷ isLL((x :: rest) ++ [x_head3]))%I
    with "[HisLL_xs3]" as "HisLL_xs3".
    {iNext. done. }
    unfold isLL.
    iDestruct "HisLL_xs3" as "[Htail3 #Hrest3]".
    unfold isLL_chain.
    destruct (@exists_last _ (x :: rest)) as (ys & n & Hys); first done.
    iAssert (▷ (x_head3 +ₗ 1) ↦□ SOMEV #n )%I with "[Hrest3]" as "Hheadnext3" .
    {
      iNext. iApply(chain_last_next ys n x_head3).
      replace(ys ++ [n; x_head3]) with ((x :: rest) ++ [x_head3]) by (rewrite Hys -app_assoc //).
      iExact "Hrest3".
    }
    wp_load.
    iMod ("Hclose3" with "[HγAbst3 Htail3 Hl_head3 Hl_tail3 HγHead_ap_xhead3 HγTail_ap_xtail3 HγLast_ap_xlast3]") as "_".
    {
      iNext. unfold queue_invariant.
      iExists xs_v3.
      iFrame.
      iExists ((x :: rest) ++ [x_head3]), (x :: rest).
      iFrame "∗ #".
      iPureIntro.
      split.
      - reflexivity.
      - done.       
    }
    iModIntro.
    wp_let.
    wp_bind(! #(l_head))%E.
    iInv "Hinv" as "(%xs_v5 & HγAbst5 & %xs5 & %xs_queue5 & %x_head5 & %x_tail5 & %x_last5 & >%Hxs_eq5 & HisLL_xs5 & >%HisLast_xlast5 & >#Hvals5 & >Hl_head5 & >Hl_tail5 & HγHead_ap_xhead5 & >#Hxhead_ar_γTail5 & HγTail_ap_xtail5 & >#Hxtail_ar_γLast5 & HγLast_ap_xlast5)"  "Hclose5".
    wp_load.
    iMod("Hclose5" with "[HγAbst5 HisLL_xs5 Hl_head5 Hl_tail5 HγHead_ap_xhead5 HγTail_ap_xtail5 HγLast_ap_xlast5]" ) as "_".
    {
      iNext. unfold queue_invariant.
      iExists xs_v5. iFrame.
      iExists xs_queue5.
      iFrame "∗ #".
      iPureIntro.
      split; done.
    }

   iModIntro.
   wp_pures.
   case_bool_decide as Heq5.
   -- wp_pures. 
      case_bool_decide as Heq5'.
      ++ wp_pures.
        wp_bind(CmpXchg #l_tail #x_tail2 #n)%E.
        iInv "Hinv" as "(%xs_v6 & HγAbst6 & %xs6 & %xs_queue6 & %x_head6 & %x_tail6 & %x_last6 & >%Hxs_eq6 & HisLL_xs6 & >%HisLast_xlast6 & >#Hvals6 & >Hl_head6 & >Hl_tail6 & HγHead_ap_xhead6 & >#Hxhead_ar_γTail6 & HγTail_ap_xtail6 & >#Hxtail_ar_γLast6 & HγLast_ap_xlast6)"  "Hclose6".
        wp_cmpxchg as Hsuc | Hfail.
        iDestruct (Abs_Reach_Concr with "Hxtail_ar_γLast6 HγLast_ap_xlast6")
          as "[#Hreach_last HγLast_ap_xlast6]".         
        iDestruct (reach_case with "Hreach_last") as "[%Heq6 | Hxeq6]".
          --- subst. 
          destruct HisLast_xlast6 as [rest6 HisLast_xlast6].
          rewrite HisLast_xlast6.
          iDestruct "HisLL_xs6" as "[Hnone _]".
          simplify_eq.
          iDestruct(pointsto_agree with "Hheadnext3 Hnone") as %?.
          discriminate H.
          --- iDestruct "Hxeq6" as (p) "[Htailnext6 Htailnextvalue6]". 
              simplify_eq. subst.
              iDestruct(pointsto_agree with "Htailnext6 Hheadnext3") as "%Hpn".
              simplify_eq.
              iMod(Abs_Reach_Abs with "Htailnextvalue6 HγLast_ap_xlast6") as "[Hlastn HγLast_ap_xlast6]".
              iDestruct(reach_from_is_node with "Htailnextvalue6") as (w_n) "#Hnewnode".
              iPoseProof (reach_one_step x_head5 n w w_n
                with "Hxhead_node Hnewnode Htailnext6") as "#Hstep".
              iMod (Abs_Reach_Advance with "HγTail_ap_xtail6 Hstep")
                  as "[HγTail_ap_xtail6 _]".
              iMod (Abs_Reach_Abs with "Htailnextvalue6 HγLast_ap_xlast6")
                as "[#Hlastn2 HγLast_ap_xlast6]".
        iMod("Hclose6" with "[HγAbst6 HisLL_xs6 Hl_head6 Hl_tail6 HγHead_ap_xhead6 HγTail_ap_xtail6 HγLast_ap_xlast6]" ) as "_".
        {
         iNext. unfold queue_invariant.
         iExists xs_v6.
         iFrame "HγAbst6". 
         iExists (xs_queue6 ++ [x_head6]), xs_queue6, x_head6, n, x_last6.
         iFrame "∗ #".
         iPureIntro.
          split; done.
        }
        iModIntro.
        wp_pures.
        iApply ("IH" with "HP Hφ").
        
        --- iMod ("Hclose6" with "[HγAbst6 HisLL_xs6 Hl_head6 Hl_tail6 HγHead_ap_xhead6 HγTail_ap_xtail6 HγLast_ap_xlast6]") as "_".
        {
          iNext. unfold queue_invariant.
          iExists xs_v6.
          iFrame "∗ #".
          iPureIntro.
          split; done. 
          
          }
          iModIntro.
          wp_pures.
          iApply ("IH" with "HP Hφ").
        ++ admit.
        -- wp_pures. iApply ("IH" with "HP Hφ").
        +admit.
        









