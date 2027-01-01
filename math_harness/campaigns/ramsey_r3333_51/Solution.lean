import Init

namespace RamseyR3333

def IsTriangleFree4Coloring (n : Nat) (c : Nat → Nat → Nat) : Prop :=
  (∀ u v, u < v → v < n → c u v < 4) ∧
  ∀ u v w, u < v → v < w → w < n → ¬ (c u v = c v w ∧ c v w = c u w)

def IsBijectionOn (n : Nat) (f : Nat → Nat) : Prop :=
  (∀ x, x < n → f x < n) ∧
  (∀ x y, x < n → y < n → f x = f y → x = y) ∧
  (∀ y, y < n → ∃ x, x < n ∧ f x = y)

def IsColoringIso (n : Nat) (c₁ c₂ : Nat → Nat → Nat) (π σ : Nat → Nat) : Prop :=
  IsBijectionOn n π ∧
  IsBijectionOn 4 σ ∧
  ∀ u v, u < n → v < n → u ≠ v → c₂ (π u) (π v) = σ (c₁ u v)

def colorAt (tbl n u v : Nat) : Nat :=
  (tbl >>> (2 * (n * u + v))) % 4

def chungK50Table : Nat :=
  0x20000000055555555ffffffff80000000055555555ffffffff035a9eddbc5a9211870a8eccb0c5a6b77e35a68442d0a2b33e0539adebd5c9a1281078acebc05c6a7be7536a48240d2a3be30a935dbeda9c51821a870cbec0a6c57eb7a6354284a2d03eb309a53bdde9a5c81128a07bcce06a5ce77b6a5324482a0de33b0eddb35a92118c5a9eccb70a80b77ec5a6844235a6b33ed0a20debd539a12815c9acebc078a07be75c6a4824536a3be30d2a0dbeda9351821a9c5cbeca87007eb7a6c54284a6353eb3a2d00bdde9a5381129a5cbcce8a070e77b6a5c24486a53e33b2a0d5c5a921180fab23381fab6779535a684420fae8cc24fae9dd655c9a1281f0ba3283f1ba76975536a4824f0eac82cf4ead96d5a9c51821ab0f3823ab1f79675a6354284ae0fc28cae4fd69d59a5c8112baf08332baf1977656a532448eaf02cc8eaf46dd952118c5a923380fab67791fab5844235a68cc20fae9dd64fae512815c9a3283f0ba7697f1ba54824536ac82cf0ead96df4ea51821a9c53823ab0f7967ab1f54284a635c28cae0fd69dae4f581129a5c8332baf09776baf1524486a532cc8eaf06dd9eaf4f70a8eccb1fab677910a86449fd0a2b33e4fae9dd640a29116f078acebcf1ba7697018a4694f0d2a3be3f4ead96d042a1961fa870cbecab1f7967a8104964fa2d03eb3ae4fd69da2401691f8a07bccebaf197768a019446f2a0de33beaf46dd92a046119feccb70a867791fab644910a8fb33ed0a29dd64fae911640a2fcebc078a7697f1ba4694018af3be30d2ad96df4ea1961042afcbeca8707967ab1f4964a810f3eb3a2d0d69dae4f1691a240fbcce8a079776baf194468a01fe33b2a0d6dd9eaf461192a04

def twistedK50Table : Nat :=
  0x20000000055555555ffffffff80000000055555555ffffffff03d6db6b6c16186867c2cb2b20c77adda6344a11a6d33acca20d1e7e76a1d24246ac4e3e32a074dbb9da4718891a31cbb8ca05f3e6a5e50c26a520f7e2a0e0b9ca5b77893a5844b8da0b330e6e16ed7262d6214e2e42ec306fa49d7b60a791482fa18c3b0be5625ef8256e520be0260ef0db99879f1899b490cb88938f076af53ad46a05ca132af07ac09db97ce9918943298cb83de80a75deb39a45128c9a30ceb780e9779acd29449a31e8338adc05ad6feb15a16028d0ac2feb40aabff554aa800557aabff0015c161868603e38e8e17e79e9e5344a11a60cca33ae4dda77ae51d24246a332c2cea736d6dea54718891acc388b3adc799b7a550c26a52f002eaf2f516eaf65893a58448b0af8cc9b4af9dd5262d62142e23e23c6e63e67d560a79148e0acb3c8e5acb7d958256e52082fe2f2096fe2f6551899b49038bb8cb079bb8db5546a05ca1cea0f0a3dea5f1a7591894329b38bc02bb79bd46b5a45128c9acf3280badf7691b529449a312bccba036bddba4755a16028dfa3e0283fa7e56935aa800557aa800ffcaa955ffcf7c2cb2b217e79e9e14249292fd33acca24dda77ae411a44a2fc4e3e32a736d6dea4061612af31cbb8cadc799b7a1049984af0f7e2a0ef516eaf605162a06fb8da0b339b4af9dd984a0911fe2e42ec36e63e67d62602641f2fa18c3be5acb7d925a08419fbe0260ef96fe2f6596022065fcb88938f79bb8db549888185f32af07acdea5f1a712a501a4f8cb83de8b79bd46b84981468fa30ceb78adf7691ba1046918fe8338adc6bddba4768118a44f0ac2feb4fa7e56930a425690faabff001aa955ffcaa955000

def chungK50 (u v : Nat) : Nat := colorAt chungK50Table 50 u v

def twistedK50 (u v : Nat) : Nat := colorAt twistedK50Table 50 u v

private def k49Z7xZ7Table : Nat :=
  0x1a414894ceef7bb7e6cc488501a614894ceef7bb7d6cc488501a214b94ceef7bb716cd488901a214394deeffbb716c148a9012217394deedfbb316e14869012213397deedfbb31621486905221339bdeedfbb31621422141a414894ceef7bb7e6cc522101a614894ceef7bb7d6cc522101a214b94ceef7bb716cc522901a214394deeffbb716c85229012217394deedfbb316c85269012213397deedfbb31688506905221339bdeedfbb315b3122141a414894ceef7bb7e5b3122101a614894ceef7bb7c5b3522101a214b94ceef7bb7c5b0522901a214394deeffbb4c5b85229012217394deedfbbcc5885269012213397deedfbacc588506905221339bdeedfbedf9b3122141a414894ceef7aedf5b3122101a614894ceef7eedc5b3522101a214b94ceef7eedc5b0522901a214394deef7eecc5b85229012217394deef7eecc5885269012213397deeb7eecc588506905221339bdefbdeedf9b3122141a414894cebbdeedf5b3122101a614894cfbbdeedc5b3522101a214b94c7bbfeedc5b0522901a214394f7bb7eecc5b85229012217394f7bb7eecc5885269012213396f7bb7eecc588506905221339533bbdeedf9b3122141a4148a533bbdeedf5b3122101a6148e533bbdeedc5b3522101a2148e537bbfeedc5b0522901a214ce537bb7eecc5b85229012214ce5f7bb7eecc5885269012214ce6f7bb7eecc588506905220522533bbdeedf9b3122141a48522533bbdeedf5b3122101a4852e533bbdeedc5b3522101a8850e537bbfeedc5b05229018885ce537bb7eecc5b85229014884ce5f7bb7eecc5885269014884ce6f7bb7eecc58850690

private def k49Z7xZ7 (u v : Nat) : Nat := colorAt k49Z7xZ7Table 49 u v

private def chungWitnessTable : Nat :=
  0x9609207526127136537d06907916d17106107516517926927d36d37106907516d17926127d36536104507d04506924d27524d29e08e09a18a1b218a1b608e0aa18e1ae08a09a18e19e08a0b66ae6b27aa7be4a64ba5a25be2a62ba3a23b60ae0b21aa1b62a22b23a63be0aa0ba1ae1b20a20b61a61ba2aa2be3ae3b20aa0b61ae1ba2a22be3a63a20860be0860aa28e2b628e27526127136537d06907916d17106107516517926927d36d37106907516d17926127d36536104507d04506924d27524d29e08e09a18a1b218a1b608e0aa18e1ae08a09a18e19e08a0b66ae6b27aa7be4a64ba5a25be2a62ba3a23b60ae0b21aa1b62a22b23a63be0aa0ba1ae1b20a20b61a61ba2aa2be3ae3b20aa0b61ae1ba2a22be3a63a20860be0860aa28e2b628e2c4cc0cc55c15c50c105d3308550348553102c50c10c44c04797344c42c02c55c15c44c04c53c13790302c42c025d04d0b4fb0f5cd54d4cc40cb285d3b685509225535c8408b0f90fb64797a0f88f784544a0f90f7824c2b22790b4f88f34220278d78cb5cb52b1db149e3308960348963102a14a125cc5c4ba734454854291c9184c84c489d898ba030240d402c51c11c54c14511309592349c51c115121437d6305c45c05c54c14c43c03c52c12c45c05c43c037d1343b4eb0e59149148d44d58c50cb29511b69592589449963512b257d6b4e94e7c5505a4e8ce7c3483a4e94eb0e8ceb637d17cd7cc303243b5cb55b1db139213099a2349a55a53922143be630558d58595d9595095038dc8d948948544c443be1343c4ec0e5d1180c52c1255138a5d23cac40c00c57c17c46c067153c6712380c40c00c46c06c51c115cf54f48e44e711491bcdb8d9a05d154a48abaa551bea5d2a8d80d7065c6b8d98dbe6715ba0712bcd80da8d98d700440bdebd0b9fb963c028070f70e9e1180a96a9096138a9e23ca5ca5c099e99a54e546b253c6b2238048f48044a44681f81ac53c135901c159338b5103cbc56c16c41c01754387c47c07c41c017533c1c50c10c47c074cf40f58e50ebccb8c7504d050b4cb9e1590bab593beb510747587acc84cba7754bcc9ccb8c84cbe1753741401acc9ccbdebd7b9fb9174f74e3812c1ad7ad19a01c19a338b9203cb9df9db58b581b6438750f5074ce4c1b633c185e85b40b407c48c08c51c11c54c14c40c00c57c17694206c46c06c40c00693240c46c06c51c11b285d3b295119a05d150c4cc6914d1a4ba0b4c94495c8508b0b80b6865c6a26694a4b98ba0b80ba60693b0b98b6804409e33089213099e1180b16b10300200689688a58a56a19a105cc5c099c999aa42065095064c84c0aa324044c44681c818c55c15c50c10c56c16c41c01c47c076d52476d2201c41c01c50c10c47c07b68550b6959254d48d9e1590a4aa0a6d04905895494884086c7587b4a84aa0a9caa676d5a216d2a4a84a6c1401b4a9ca9603489a2349b57b519a01c16c96c8341241a58a51a19a179dd9d858d581548547ae5247ae220148948185d85940d407c4ac0a616284c44c04c42c02c55c15c44c04c53c13c42c026112c292255358e44ebaa551bab5934cb44b58a54a5914d1ac9a89aa4616ac9909b89889604544b899096024c2a89889ae2611963102b94b9296138a9a338badaad4a9ba9238228260b60aa2628458b58454e54291e91b4ce4c489e89a44a442a212c2c45c056572c5c54c14c43c03c52c12c45c05650283c43c035cf40f963512bea5d2beb5105cb50b48a40aac8a885d0490a88948ae5657645505bc88c8643483bc8948aa3650ac88c8bd5bd39221439e23ca9203cbadaad3a9ba9564b64a3c32c35ca5c5a672c595f95a50f5038df8db48f485a6028340b403c44c04c5dc1dc58c187db10075814075b30ac58c18b07907b257d6a8780774c58cb078076ca58aaa4616a879477566d69479077c57456c46049207db960758b2a75b7c06007cc7c4be630574a740b14b106cc6c0a95a90a2628460a60530028058558495a95491c915beb100b68140b6b30a81c81ac59c19c5cc1c71910179a141c59c1971a34bb64797b4694670d5cdac684668b5cbb46846ac6906ae565794690671769768564578470492171996179a781641b6b71aba734478d785b55b5170b701ad4ad168d68164b644a672c55c55c43412c195d95491b915b29101baa14185d85bb2a34bc46c067d9388c5ac1a7591827da1c2a058857ce50eb85985ba7754a26694a059c5b858856485087c77476866467d46549c5985ba87d97426829a27599e27da7c87c2b96b9274e746b64387aa420668868764e642a17a129d89d699e997382202507506be938889e898b69182bea1c2c5bc1b7983c979b1837181c378f54fa448c4be6715bc49c4a44984a676d5609549bc48c46c76077867069c49847956157036c3be97989a379b9e3718bd7bd3789783b253c670f7076c96c6ae5247a56a5360f6039df9d69999975475463c32438df8d9ba83c9bab183b281c3c40c00c59c19c5cc1ca039037ce48eba0712b83843a03803a216d2b839036484889207db921719ba87d97046c47d26528438036c16417c07007c87c4b94b91b2238070e7016c86c0ae220164e644a14a10beb100b29101be938891e91820004048148085e850818811c5dc1dc58c1878f4cfa42942bc2802be1753a60693a428426094c9bc294296075896179a745685be9798842802793613781741680600bd5bd078978574f740b633c1aa3240689681a55a5160f605b68140baa14195f959ba83c94c14c03c004085985081f811c42c02b22790b018c1a8198174c40cb019816ca40aa81881aa3650b2a75b7866469a27599a379b6c36437827427506d08c1881ba030278c78374a746b16b136cc6c6a96a9264a642a60283b6b30a99c99ab69182bab1838dc8d289a8932820c2403402b40880b637d170d44dac09c068b44bb409c0ae2611ac08c07c7607b6b71a9e27da9e37187c37036826028c08807116917cd7c2be1343b57b5270b707ad7ad368d687a212c260b6039dd9dbb2a34bbea1c2b281c38db8d289d8934434423420c2c6cc2c9555d58104d09d35d39505509535538105d0c64c24b97797c62c22955795c64c248d3793b90790c62c221c00c095e8deb8f80fb8f9cf7181c375814051214394f8cf957817754387b959d59cf8cfb9381394f80f7123809d08d0851491914594911511992592851591912512bd67d6c65c259147d4c63c238927d2c65c25c63c23bd17d191f89f181081bce98ebce84e71910175918290e88e5531027153c691685698e88ebd499490e84ebd28529918917533c1c6ec2e9d15d18925529515519d25d2c60c209d7717c66c26b15715b12712c60c20c66c26851711b0d88db0d94d3010819dc85c5901c19cd84d79a1417da1c2b1795794d84d9d58957d6305790302952852b118919cd88d8d3513990590993593910510996756c61c21b54754c67c27c61c21b53753810750c67c27b4c90cb4c8cc99d81d3400c098c80c5d118079b1837db10090c80cb569167973449948d49138137d134398c8ccb508d0c68c288514d19145d4c60c209d7697a94694c66c26c60c20a93693c66c268516917181c37191015901c19cb84b2810c19da85aa8b90ba8b8cba9791790b84b6162849d48d4913853650283a918d19cb8cb9555958104909966d6c61c21c67c27ad56d5ad26d2c61c218106d0c67c2775814075918298a80a5d118099b81b2c0080aca88aaca94a94a80aad69569958956572c56112c295281298a88aad0890c6ac2aa16616c64c24c62c22955615c64c248d3613c62c22a116115121439498c979a14179b183a09989a098491810c19588d8694206956856a159959898c9a138539498499918d16d2201c65c25a57657914654c63c23892652c65c25a50650c63c239088885531027da1c27db100a48808a489c89198991c00809178176d52479c8888a549d4908808a528126932409d0890c64c24b5d7dda186d8bdb7dbb58758b5b75ba187d8b5fa1f7153c6bdd99dbc7ac7a1b99bb47a07694206bd8ad83462c6b56ad6a07987bc79875103cb55034871a34bb47ac7a59699b1c79cb19719b9a79aa59799b1a71a754387b1ea5eb86a86b9c9dcb06a46a5a9dab99a996d5247b17a97307287b869c6a469c651130955138ab06a8675b30ac66c26bd97d9a9a75ab59759bda7dab5f91fb45a45bdda9d797344616284b5aa5aa99919bc5a85a85905b459053c4244bd4a547983c9bc5a455923495d23caadb71bb98798b9b79bb18718b04a04b1e95e7d6305b9cadcb1ba1b6572c5b84ac4ad8958b04944ac4944b95a15385205b84a047d938859338b5d3308c60c20a596d9b1c7dcb1f89fb03a43790302bdcadcb1ba5b6112c2ad9899bc3ac35103cb5113097983c9bc3a433c2242bd2a52b03883ac3883b5d79da18698b42a02b5e8deb9da9d7d1343650283b5aa1ab82a82a988d855034855138ab82a027d9388b93a13383203a828c2b428c2c62c22712380b5ea5eb9d81db81ac1a5b81bb41a41b99ad969324071a34bb41ac159234959338bb81801a418013402c0b50ad0b1fa1f7533c1bc0a80bdc85cb00a00a1a85a6d2201bd8a98b00a8075b30a5d23ca5d3308a00840bc0840b11a91301281b0c34c5451c54000c0b08308b483489021024001c0904304b443448822025453859042044c3383b02302882342441081504184b09309b49349441181943143b053059453455043c48c32434823c29452458c3303b43343b8e3ce980180482142b8a38abca3ca8002805c7307986386bc63c6b803808003c09862864413014c31039c11c1b8b38bbcb3cb5863468412c1b873879c73c7841381bc13c14003409c72c7a082484410c15041c48003005c7287a06206986246800200a402409863064412815451854000805862c68413419c7207a47247a012018412414002c09c7347a8a2caa842849042c48823825452059043844c3203882282ac22c2945285ac52c55042448c33c34822429453c5a832838c32c390414474d3cd6082c8900100940140b0a30a6083c864928970c38c901101941141649389b4b34b9861c6b8838868a34a9821829c21c26cb30bbc93c99831839c31c38000406492c970c3cc74d38d6082888820c2

-- Binary-tree bounded universal checker on [lo, hi) within [x, x + 2^d)
private def allRange (P : Nat → Bool) (lo hi : Nat) : Nat → Nat → Bool
  | 0, x => if Nat.ble lo x && Nat.blt x hi then P x else true
  | d + 1, x =>
    let half := 2 ^ d
    let left := if Nat.ble (x + half) lo || Nat.ble hi x then true else allRange P lo hi d x
    if left then
      let x' := x + half
      if Nat.ble (x' + half) lo || Nat.ble hi x' then true else allRange P lo hi d x'
    else false

private theorem bool_and_elim {a b : Bool} (h : (a && b) = true) : a = true ∧ b = true := by
  cases a <;> cases b <;> first | exact ⟨rfl, rfl⟩ | cases h

private theorem bool_or_elim {a b : Bool} (h : (a || b) = true) : a = true ∨ b = true := by
  cases a <;> cases b <;> first | exact Or.inl rfl | exact Or.inr rfl | cases h

private theorem ble_true_of_le {a b : Nat} (h : a ≤ b) : Nat.ble a b = true := by
  cases hb : Nat.ble a b
  · exact False.elim (Nat.not_le_of_gt (Nat.gt_of_not_le (fun hle => by
      have := Nat.ble_eq_true_of_le hle
      rw [hb] at this
      cases this)) h)
  · rfl

private theorem ble_false_of_lt {a b : Nat} (h : b < a) : Nat.ble a b = false := by
  cases hb : Nat.ble a b
  · rfl
  · exact False.elim (Nat.not_lt_of_ge (Nat.le_of_ble_eq_true hb) h)

private theorem blt_true_of_lt {a b : Nat} (h : a < b) : Nat.blt a b = true :=
  ble_true_of_le h

private theorem lt_of_blt_true {a b : Nat} (h : Nat.blt a b = true) : a < b :=
  Nat.le_of_ble_eq_true h

private theorem beq_true_of_eq {a b : Nat} (h : a = b) : (a == b) = true := by
  subst h
  exact Nat.beq_refl a

private theorem eq_of_beq_true {a b : Nat} (h : (a == b) = true) : a = b :=
  Nat.eq_of_beq_eq_true h

private theorem bne_true_of_ne {a b : Nat} (h : a ≠ b) : (a != b) = true := by
  unfold bne
  cases hb : (a == b)
  · rfl
  · exact False.elim (h (Nat.eq_of_beq_eq_true hb))

private theorem ne_of_bne_true {a b : Nat} (h : (a != b) = true) : a ≠ b := by
  intro heq
  subst heq
  unfold bne at h
  rw [beq_true_of_eq rfl] at h
  cases h

private theorem allRange_sound (P : Nat → Bool) (lo hi : Nat) :
    ∀ d x y,
      allRange P lo hi d x = true →
      x ≤ y → y < x + 2 ^ d →
      lo ≤ y → y < hi →
      P y = true
  | 0, x, y, h, hxy, hyx, hlo, hhi => by
    have hyx' : y ≤ x := Nat.le_of_lt_succ hyx
    have heq : x = y := Nat.le_antisymm hxy hyx'
    subst heq
    unfold allRange at h
    rw [ble_true_of_le hlo, blt_true_of_lt hhi] at h
    exact h
  | d + 1, x, y, h, hxy, hyx, hlo, hhi => by
    unfold allRange at h
    dsimp only at h
    match Nat.lt_or_ge y (x + 2 ^ d) with
    | Or.inl hside =>
      have h1 : Nat.ble (x + 2 ^ d) lo = false :=
        ble_false_of_lt (Nat.lt_of_le_of_lt hlo hside)
      have h2 : Nat.ble hi x = false :=
        ble_false_of_lt (Nat.lt_of_le_of_lt hxy hhi)
      rw [h1, h2] at h
      cases hL : allRange P lo hi d x
      · rw [hL] at h; cases h
      · exact allRange_sound P lo hi d x y hL hxy hside hlo hhi
    | Or.inr hge =>
      have hyx2 : y < x + 2 ^ d + 2 ^ d := by
        rw [Nat.pow_succ, Nat.mul_two, ← Nat.add_assoc] at hyx
        exact hyx
      have h1 : Nat.ble (x + 2 ^ d + 2 ^ d) lo = false :=
        ble_false_of_lt (Nat.lt_of_le_of_lt hlo hyx2)
      have h2 : Nat.ble hi (x + 2 ^ d) = false :=
        ble_false_of_lt (Nat.lt_of_le_of_lt hge hhi)
      cases hL : (if (Nat.ble (x + 2 ^ d) lo || Nat.ble hi x) = true then true else allRange P lo hi d x)
      · rw [hL] at h; cases h
      · rw [hL] at h
        rw [h1, h2] at h
        exact allRange_sound P lo hi d (x + 2 ^ d) y h hge hyx2 hlo hhi

private def checkW (cuv : Nat) : Nat → Nat → Nat → Bool
  | 0, _, _ => true
  | k + 1, ru, rv =>
    if ru % 4 == cuv then
      if rv % 4 == cuv then false
      else checkW cuv k (ru / 4) (rv / 4)
    else
      checkW cuv k (ru / 4) (rv / 4)

private theorem checkW_sound (cuv : Nat) :
    ∀ k ru rv j,
      checkW cuv k ru rv = true →
      j < k →
      ¬ ((ru / 4 ^ j) % 4 = cuv ∧ (rv / 4 ^ j) % 4 = cuv)
  | 0, _, _, _, _, hj => False.elim (Nat.not_lt_zero _ hj)
  | k + 1, ru, rv, 0, h, _ => by
    rw [Nat.pow_zero, Nat.div_one, Nat.div_one]
    unfold checkW at h
    intro ⟨h1, h2⟩
    rw [beq_true_of_eq h1, beq_true_of_eq h2] at h
    cases h
  | k + 1, ru, rv, j + 1, h, hj => by
    have hrec : checkW cuv k (ru / 4) (rv / 4) = true := by
      unfold checkW at h
      cases h1 : (ru % 4 == cuv)
      · rw [h1] at h; exact h
      · rw [h1] at h
        cases h2 : (rv % 4 == cuv)
        · rw [h2] at h; exact h
        · rw [h2] at h; cases h
    have ih := checkW_sound cuv k (ru / 4) (rv / 4) j hrec (Nat.lt_of_succ_lt_succ hj)
    have hpow : 4 ^ (j + 1) = 4 * 4 ^ j := by
      rw [Nat.pow_succ, Nat.mul_comm]
    rw [hpow, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
    exact ih

private def checkAllTriples (tbl n : Nat) : Bool :=
  let rowMask := 2 ^ (2 * n)
  allRange (fun u =>
    let ru := (tbl >>> (2 * n * u)) % rowMask
    allRange (fun v =>
      let cuv := (ru >>> (2 * v)) % 4
      let rv := (tbl >>> (2 * n * v)) % rowMask
      checkW cuv (n - 1 - v) (ru >>> (2 * (v + 1))) (rv >>> (2 * (v + 1)))) (u + 1) n 6 0) 0 n 6 0

private theorem my_mul_add_div {m : Nat} (hm : 0 < m) : ∀ k r, (m * k + r) / m = k + r / m
  | 0, r => by rw [Nat.mul_zero, Nat.zero_add, Nat.zero_add]
  | k + 1, r => by
    rw [Nat.mul_succ, Nat.add_right_comm, Nat.add_div_right _ hm, my_mul_add_div hm k r,
        Nat.add_right_comm]

private theorem mod_two_pow_shift_mod4 (x n w : Nat) (hw : w < n) :
    (((x % 2 ^ (2 * n)) >>> (2 * w)) % 4) = ((x >>> (2 * w)) % 4) := by
  rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
  have h1 : w + 1 ≤ n := hw
  have hwn : n = (w + 1) + (n - (w + 1)) := (Nat.add_sub_of_le h1).symm
  have hsplit : 2 * n = 2 * w + (2 + 2 * (n - (w + 1))) := by
    calc 2 * n = 2 * ((w + 1) + (n - (w + 1))) := by rw [← hwn]
      _ = 2 * (w + 1) + 2 * (n - (w + 1)) := Nat.mul_add 2 _ _
      _ = (2 * w + 2) + 2 * (n - (w + 1)) := by rw [Nat.mul_add, Nat.mul_one]
      _ = 2 * w + (2 + 2 * (n - (w + 1))) := Nat.add_assoc _ _ _
  have hpow : 2 ^ (2 * n) = 2 ^ (2 * w) * (4 * 2 ^ (2 * (n - (w + 1)))) := by
    rw [hsplit, Nat.pow_add, Nat.pow_add]
  have hq : x = 2 ^ (2 * w) * (4 * (2 ^ (2 * (n - (w + 1))) * (x / 2 ^ (2 * n)))) + x % 2 ^ (2 * n) := by
    calc x = 2 ^ (2 * n) * (x / 2 ^ (2 * n)) + x % 2 ^ (2 * n) := (Nat.div_add_mod x (2 ^ (2 * n))).symm
      _ = 2 ^ (2 * w) * (4 * 2 ^ (2 * (n - (w + 1)))) * (x / 2 ^ (2 * n)) + x % 2 ^ (2 * n) := by rw [hpow]
      _ = 2 ^ (2 * w) * (4 * (2 ^ (2 * (n - (w + 1))) * (x / 2 ^ (2 * n)))) + x % 2 ^ (2 * n) := by
        rw [Nat.mul_assoc, Nat.mul_assoc]
  have hpos : 0 < 2 ^ (2 * w) := Nat.pow_pos (Nat.zero_lt_two)
  have hdiv2 : x / 2 ^ (2 * w) =
      4 * (2 ^ (2 * (n - (w + 1))) * (x / 2 ^ (2 * n))) + (x % 2 ^ (2 * n)) / 2 ^ (2 * w) := by
    calc x / 2 ^ (2 * w)
        = (2 ^ (2 * w) * (4 * (2 ^ (2 * (n - (w + 1))) * (x / 2 ^ (2 * n)))) + x % 2 ^ (2 * n)) / 2 ^ (2 * w) := by
          rw [← hq]
      _ = 4 * (2 ^ (2 * (n - (w + 1))) * (x / 2 ^ (2 * n))) + (x % 2 ^ (2 * n)) / 2 ^ (2 * w) :=
          my_mul_add_div hpos _ _
  rw [hdiv2, Nat.mul_add_mod]

private theorem shift_div4_pow (a v j : Nat) :
    (a >>> (2 * (v + 1))) / 4 ^ j = a >>> (2 * (v + 1 + j)) := by
  rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul]
  have h4 : (4 : Nat) ^ j = 2 ^ (2 * j) := by
    have : (4 : Nat) = 2 ^ 2 := rfl
    rw [this, ← Nat.pow_mul]
  rw [h4, ← Nat.pow_add, ← Nat.mul_add]

private theorem row_colorAt (tbl n u w : Nat) (hw : w < n) :
    (((tbl >>> (2 * n * u)) % (2 ^ (2 * n))) >>> (2 * w)) % 4 = colorAt tbl n u w := by
  rw [mod_two_pow_shift_mod4 _ n w hw]
  unfold colorAt
  rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
      Nat.div_div_eq_div_mul, ← Nat.pow_add]
  have hexp : 2 * n * u + 2 * w = 2 * (n * u + w) := by
    rw [Nat.mul_add, Nat.mul_assoc]
  rw [hexp]

private theorem checkAllTriples_sound (tbl n : Nat) (hn : n ≤ 64)
    (hcheck : checkAllTriples tbl n = true) :
    IsTriangleFree4Coloring n (colorAt tbl n) := by
  refine ⟨fun u v _ _ => Nat.mod_lt _ (Nat.succ_pos 3), ?_⟩
  intro u v w huv hvw hwn ⟨h1, h2⟩
  unfold checkAllTriples at hcheck
  have hu_lt_n : u < n := Nat.lt_trans (Nat.lt_trans huv hvw) hwn
  have hv_lt_n : v < n := Nat.lt_trans hvw hwn
  have hu := allRange_sound _ 0 n 6 0 u hcheck (Nat.zero_le u) (Nat.lt_of_lt_of_le hu_lt_n hn) (Nat.zero_le u) hu_lt_n
  have hv := allRange_sound _ (u + 1) n 6 0 v hu (Nat.zero_le v) (Nat.lt_of_lt_of_le hv_lt_n hn) huv hv_lt_n
  have hj : w - (v + 1) < n - 1 - v := by
    rw [Nat.sub_sub, Nat.add_comm 1 v]
    exact Nat.sub_lt_sub_right hvw hwn
  have hbad := checkW_sound _ (n - 1 - v) _ _ (w - (v + 1)) hv hj
  rw [shift_div4_pow, shift_div4_pow] at hbad
  have hwidx : v + 1 + (w - (v + 1)) = w := Nat.add_sub_of_le hvw
  rw [hwidx] at hbad
  rw [row_colorAt tbl n u v hv_lt_n,
      row_colorAt tbl n u w hwn,
      row_colorAt tbl n v w hwn] at hbad
  exact hbad ⟨(h1.trans h2).symm, h1.symm⟩

private theorem k49_check : checkAllTriples k49Z7xZ7Table 49 = true := by rfl

private theorem chung_check : checkAllTriples chungK50Table 50 = true := by rfl

private theorem twisted_check : checkAllTriples twistedK50Table 50 = true := by rfl

theorem ramsey_3333_k49_z7x7 : ∃ c, IsTriangleFree4Coloring 49 c :=
  ⟨k49Z7xZ7, checkAllTriples_sound k49Z7xZ7Table 49 (Nat.le_of_ble_eq_true rfl) k49_check⟩

theorem ramsey_3333_ge_51_chung : IsTriangleFree4Coloring 50 chungK50 :=
  checkAllTriples_sound chungK50Table 50 (Nat.le_of_ble_eq_true rfl) chung_check

theorem ramsey_3333_ge_51_twisted : IsTriangleFree4Coloring 50 twistedK50 :=
  checkAllTriples_sound twistedK50Table 50 (Nat.le_of_ble_eq_true rfl) twisted_check

-- Non-isomorphism proof via per-edge same-diagonal monochromatic C_4 invariant:
-- Every edge (u, v) in chungK50 has >= 2 distinct same-diagonal monochromatic C_4s,
-- whereas edge (0, 27) in twistedK50 has only the unique pair {9, 10}.

private def IsSameDiagC4 (c : Nat → Nat → Nat) (u v w x : Nat) : Prop :=
  w < 50 ∧ x < 50 ∧ w ≠ x ∧ w ≠ u ∧ w ≠ v ∧ x ≠ u ∧ x ≠ v ∧
  c u w = c v w ∧ c u w = c u x ∧ c u w = c v x ∧ c w x = c u v

private def checkTwisted027 : Bool :=
  let c027 := twistedK50 0 27
  allRange (fun w =>
    if w != 0 && w != 27 && (twistedK50 0 w == twistedK50 27 w) then
      let c0w := twistedK50 0 w
      allRange (fun x =>
        if x != w && x != 0 && x != 27 &&
           (twistedK50 0 x == c0w) &&
           (twistedK50 27 x == c0w) &&
           (twistedK50 w x == c027)
        then (w == 9 && x == 10) || (w == 10 && x == 9)
        else true) 0 50 6 0
    else true) 0 50 6 0

private theorem checkTwisted027_ok : checkTwisted027 = true := by rfl

private theorem le50_64 : 50 ≤ 64 := Nat.le_of_ble_eq_true rfl

private theorem twistedK50_0_27_unique (w x : Nat)
    (h : IsSameDiagC4 twistedK50 0 27 w x) :
    (w = 9 ∧ x = 10) ∨ (w = 10 ∧ x = 9) := by
  rcases h with ⟨hw50, hx50, hwx, hw0, hw27, hx0, hx27, he1, he2, he3, he4⟩
  have hw := allRange_sound _ 0 50 6 0 w checkTwisted027_ok
    (Nat.zero_le w) (Nat.lt_of_lt_of_le hw50 le50_64) (Nat.zero_le w) hw50
  dsimp only at hw
  rw [bne_true_of_ne hw0, bne_true_of_ne hw27, beq_true_of_eq he1] at hw
  have hx := allRange_sound _ 0 50 6 0 x hw
    (Nat.zero_le x) (Nat.lt_of_lt_of_le hx50 le50_64) (Nat.zero_le x) hx50
  have hxw : x ≠ w := fun heq => hwx heq.symm
  rw [bne_true_of_ne hxw, bne_true_of_ne hx0, bne_true_of_ne hx27,
      beq_true_of_eq he2.symm, beq_true_of_eq he3.symm, beq_true_of_eq he4] at hx
  match bool_or_elim hx with
  | Or.inl hA =>
    have ⟨h1, h2⟩ := bool_and_elim hA
    exact Or.inl ⟨eq_of_beq_true h1, eq_of_beq_true h2⟩
  | Or.inr hB =>
    have ⟨h1, h2⟩ := bool_and_elim hB
    exact Or.inr ⟨eq_of_beq_true h1, eq_of_beq_true h2⟩

private def isSameDiagC4B (u v w x : Nat) : Bool :=
  Nat.blt w 50 && Nat.blt x 50 && w != x && w != u && w != v && x != u && x != v &&
  (chungK50 u w == chungK50 v w) &&
  (chungK50 u w == chungK50 u x) &&
  (chungK50 u w == chungK50 v x) &&
  (chungK50 w x == chungK50 u v)

private theorem isSameDiagC4B_sound (u v w x : Nat)
    (h : isSameDiagC4B u v w x = true) :
    IsSameDiagC4 chungK50 u v w x := by
  unfold isSameDiagC4B at h
  have ⟨h, h11⟩ := bool_and_elim h
  have ⟨h, h10⟩ := bool_and_elim h
  have ⟨h, h9⟩ := bool_and_elim h
  have ⟨h, h8⟩ := bool_and_elim h
  have ⟨h, h7⟩ := bool_and_elim h
  have ⟨h, h6⟩ := bool_and_elim h
  have ⟨h, h5⟩ := bool_and_elim h
  have ⟨h, h4⟩ := bool_and_elim h
  have ⟨h, h3⟩ := bool_and_elim h
  have ⟨h1, h2⟩ := bool_and_elim h
  exact ⟨lt_of_blt_true h1, lt_of_blt_true h2, ne_of_bne_true h3, ne_of_bne_true h4,
    ne_of_bne_true h5, ne_of_bne_true h6, ne_of_bne_true h7, eq_of_beq_true h8,
    eq_of_beq_true h9, eq_of_beq_true h10, eq_of_beq_true h11⟩

private def checkChungWit : Bool :=
  allRange (fun v =>
    let base := v * (v - 1) / 2
    allRange (fun u =>
      let p := chungWitnessTable >>> (24 * (base + u))
      let w1 := p % 64
      let x1 := (p >>> 6) % 64
      let w2 := (p >>> 12) % 64
      let x2 := (p >>> 18) % 64
      isSameDiagC4B u v w1 x1 &&
      isSameDiagC4B u v w2 x2 &&
      !((w1 == w2 && x1 == x2) || (w1 == x2 && x1 == w2))) 0 v 6 0) 0 50 6 0

private theorem checkChungWit_ok : checkChungWit = true := by rfl

private theorem chungK50_two_c4 (u v : Nat) (huv : u < v) (hv : v < 50) :
    ∃ w1 x1 w2 x2,
      IsSameDiagC4 chungK50 u v w1 x1 ∧
      IsSameDiagC4 chungK50 u v w2 x2 ∧
      ¬ ((w1 = w2 ∧ x1 = x2) ∨ (w1 = x2 ∧ x1 = w2)) := by
  have hvv := allRange_sound _ 0 50 6 0 v checkChungWit_ok
    (Nat.zero_le v) (Nat.lt_of_lt_of_le hv le50_64) (Nat.zero_le v) hv
  have huu := allRange_sound _ 0 v 6 0 u hvv
    (Nat.zero_le u) (Nat.lt_of_lt_of_le (Nat.lt_trans huv hv) le50_64) (Nat.zero_le u) huv
  dsimp only at huu
  have ⟨h12, hne⟩ := bool_and_elim huu
  have ⟨hc1, hc2⟩ := bool_and_elim h12
  refine ⟨_, _, _, _, isSameDiagC4B_sound _ _ _ _ hc1, isSameDiagC4B_sound _ _ _ _ hc2, ?_⟩
  intro hEq
  cases hEq with
  | inl hAB =>
    rw [beq_true_of_eq hAB.1, beq_true_of_eq hAB.2] at hne
    cases hne
  | inr hAB =>
    rw [beq_true_of_eq hAB.1, beq_true_of_eq hAB.2, Bool.and_true, Bool.or_true] at hne
    cases hne

private theorem twistedK50_27_0_eq : twistedK50 27 0 = twistedK50 0 27 := by rfl

private theorem transport_c4
    (π σ : Nat → Nat)
    (hπ_lt : ∀ x, x < 50 → π x < 50)
    (hπ_inj : ∀ x y, x < 50 → y < 50 → π x = π y → x = y)
    (hPres : ∀ a b, a < 50 → b < 50 → a ≠ b → twistedK50 (π a) (π b) = σ (chungK50 a b))
    (u v w x : Nat) (hu : u < 50) (hv : v < 50) (huv : u ≠ v)
    (hπu : (π u = 0 ∧ π v = 27) ∨ (π u = 27 ∧ π v = 0))
    (hc : IsSameDiagC4 chungK50 u v w x) :
    IsSameDiagC4 twistedK50 0 27 (π w) (π x) := by
  rcases hc with ⟨hw, hx, hwx, hwu, hwv, hxu, hxv, he1, he2, he3, he4⟩
  have hπw : π w < 50 := hπ_lt w hw
  have hπx : π x < 50 := hπ_lt x hx
  have hπwx : π w ≠ π x := fun h => hwx (hπ_inj w x hw hx h)
  have hwu' : u ≠ w := fun h => hwu h.symm
  have hwv' : v ≠ w := fun h => hwv h.symm
  have hxu' : u ≠ x := fun h => hxu h.symm
  have hxv' : v ≠ x := fun h => hxv h.symm
  have hπwu : π w ≠ π u := fun h => hwu (hπ_inj w u hw hu h)
  have hπwv : π w ≠ π v := fun h => hwv (hπ_inj w v hw hv h)
  have hπxu : π x ≠ π u := fun h => hxu (hπ_inj x u hx hu h)
  have hπxv : π x ≠ π v := fun h => hxv (hπ_inj x v hx hv h)
  have e_uw : twistedK50 (π u) (π w) = σ (chungK50 u w) := hPres u w hu hw hwu'
  have e_vw : twistedK50 (π v) (π w) = σ (chungK50 v w) := hPres v w hv hw hwv'
  have e_ux : twistedK50 (π u) (π x) = σ (chungK50 u x) := hPres u x hu hx hxu'
  have e_vx : twistedK50 (π v) (π x) = σ (chungK50 v x) := hPres v x hv hx hxv'
  have e_wx : twistedK50 (π w) (π x) = σ (chungK50 w x) := hPres w x hw hx hwx
  have e_uv : twistedK50 (π u) (π v) = σ (chungK50 u v) := hPres u v hu hv huv
  rcases hπu with ⟨hpu, hpv⟩ | ⟨hpu, hpv⟩
  · rw [hpu] at hπwu hπxu e_uw e_ux e_uv
    rw [hpv] at hπwv hπxv e_vw e_vx e_uv
    refine ⟨hπw, hπx, hπwx, hπwu, hπwv, hπxu, hπxv, ?_, ?_, ?_, ?_⟩
    · rw [e_uw, e_vw, he1]
    · rw [e_uw, e_ux, he2]
    · rw [e_uw, e_vx, he3]
    · rw [e_wx, he4, ← e_uv]
  · rw [hpu] at hπwu hπxu e_uw e_ux e_uv
    rw [hpv] at hπwv hπxv e_vw e_vx e_uv
    refine ⟨hπw, hπx, hπwx, hπwv, hπwu, hπxv, hπxu, ?_, ?_, ?_, ?_⟩
    · rw [e_vw, e_uw, he1]
    · rw [e_vw, e_vx, ← he1, he3]
    · rw [e_vw, e_ux, ← he1, he2]
    · rw [e_wx, he4, ← e_uv, twistedK50_27_0_eq]

theorem ramsey_k50_non_isomorphic :
    ∀ π σ, ¬ IsColoringIso 50 chungK50 twistedK50 π σ := by
  intro π σ ⟨⟨hπ_lt, hπ_inj, hπ_surj⟩, _, hPres⟩
  rcases hπ_surj 0 (lt_of_blt_true (by rfl : Nat.blt 0 50 = true)) with ⟨u0, hu0, hπu0⟩
  rcases hπ_surj 27 (lt_of_blt_true (by rfl : Nat.blt 27 50 = true)) with ⟨v0, hv0, hπv0⟩
  have huv_ne : u0 ≠ v0 := by
    intro h
    rw [h, hπv0] at hπu0
    cases hπu0
  have hpair : ∃ u v, u < v ∧ v < 50 ∧ ((π u = 0 ∧ π v = 27) ∨ (π u = 27 ∧ π v = 0)) :=
    match Nat.lt_or_ge u0 v0 with
    | Or.inl hlt => ⟨u0, v0, hlt, hv0, Or.inl ⟨hπu0, hπv0⟩⟩
    | Or.inr hge =>
      have hvlt : v0 < u0 := Nat.lt_of_le_of_ne hge (fun h => huv_ne h.symm)
      ⟨v0, u0, hvlt, hu0, Or.inr ⟨hπv0, hπu0⟩⟩
  rcases hpair with ⟨u, v, huv, hv, hπuv⟩
  rcases chungK50_two_c4 u v huv hv with ⟨w1, x1, w2, x2, hc1, hc2, hdist⟩
  have hu : u < 50 := Nat.lt_trans huv hv
  have huv' : u ≠ v := Nat.ne_of_lt huv
  have ht1 := transport_c4 π σ hπ_lt hπ_inj hPres u v w1 x1 hu hv huv' hπuv hc1
  have ht2 := transport_c4 π σ hπ_lt hπ_inj hPres u v w2 x2 hu hv huv' hπuv hc2
  have hu1 := twistedK50_0_27_unique (π w1) (π x1) ht1
  have hu2 := twistedK50_0_27_unique (π w2) (π x2) ht2
  have hw1 : w1 < 50 := hc1.1
  have hx1 : x1 < 50 := hc1.2.1
  have hw2 : w2 < 50 := hc2.1
  have hx2 : x2 < 50 := hc2.2.1
  rcases hu1 with ⟨h1w, h1x⟩ | ⟨h1w, h1x⟩ <;> rcases hu2 with ⟨h2w, h2x⟩ | ⟨h2w, h2x⟩
  · exact hdist (Or.inl ⟨hπ_inj w1 w2 hw1 hw2 (h1w.trans h2w.symm), hπ_inj x1 x2 hx1 hx2 (h1x.trans h2x.symm)⟩)
  · exact hdist (Or.inr ⟨hπ_inj w1 x2 hw1 hx2 (h1w.trans h2x.symm), hπ_inj x1 w2 hx1 hw2 (h1x.trans h2w.symm)⟩)
  · exact hdist (Or.inr ⟨hπ_inj w1 x2 hw1 hx2 (h1w.trans h2x.symm), hπ_inj x1 w2 hx1 hw2 (h1x.trans h2w.symm)⟩)
  · exact hdist (Or.inl ⟨hπ_inj w1 w2 hw1 hw2 (h1w.trans h2w.symm), hπ_inj x1 x2 hx1 hx2 (h1x.trans h2x.symm)⟩)

end RamseyR3333
